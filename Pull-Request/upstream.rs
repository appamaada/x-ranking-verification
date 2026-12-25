//! Exercise the boundary proved in Lean using X's published parameter defaults.
//! check.sh extracts weights_from_params and weights_for verbatim. Substitute the mirrored
//! defaults for the feature service, with no live overrides.
extern crate self as xai_feature_switches;
#[macro_export]
macro_rules! param {
    ($id:ident, String, $key:literal, $value:expr) => {
        pub const $id: &str = $value;
    };
    ($id:ident, $ty:ty, $key:literal, $value:expr) => {
        pub const $id: $ty = $value;
    };
}
#[allow(non_upper_case_globals, dead_code)]
mod defaults {
    include!("published/vm-ranker/params.rs");
}
use defaults::*;

pub struct Params;
impl Params {
    fn get<T>(&self, default: T) -> T {
        default
    }
}

#[allow(non_upper_case_globals, dead_code)]
mod lean {
    include!("encodings.rs");
}
const MIN: f64 = f64::from_bits(lean::minimum);
const TINY: f64 = f64::from_bits(1);

// Home Mixer's local fallback can also supply scores to the cache.
#[allow(non_upper_case_globals)]
mod home {
    use super::{Params, lean};
    use published::weights::ValueModelWeights;
    include!("home_params.rs");
    pub(crate) struct ScoredPostsQuery {
        params: Params,
    }
    include!("home_weights.rs");

    #[test]
    fn local_offset_constants() {
        let w = weights_for(&ScoredPostsQuery { params: Params });
        assert!(!w.multiplicative && !w.multiplier_pre_offset);
        assert_eq!(w.offset_negative_sum().to_bits(), lean::negative);
        assert_eq!(w.offset_total_sum().to_bits(), lean::total);
    }
}

macro_rules! check_scorer {
    ($test:ident, $krate:ident $(, $switch:ident)?) => {
        mod $test {
            use super::*;
            use $krate::{inputs::*, phoenix_scores::PhoenixScores, scoring::*, weights::*};
            include!("default_weights.rs");

            #[test]
            fn offset_boundary() {
                let w = weights_from_params(&Params, 1);
                assert!(!w.multiplicative && !w.multiplier_pre_offset);
                let n = w.offset_negative_sum();
                let d = w.offset_total_sum();
                assert_eq!(n.to_bits(), lean::negative);
                assert_eq!(d.to_bits(), lean::total);
                assert_eq!(NEGATIVE_SCORES_OFFSET.to_bits(), lean::offset);
                assert_eq!(offset_score(0.0, &w), NEGATIVE_SCORES_OFFSET);
                assert!(offset_score(-n.next_up(), &w) < 0.0);
                assert_eq!(offset_score(-n, &w), 0.0);
                let gap = n - n.next_down();
                assert_eq!(gap.to_bits(), lean::gap);
                assert_eq!((gap / d).to_bits(), lean::quotient);
                assert_eq!(offset_score(-n.next_down(), &w), MIN);
                assert_eq!((MIN / 4.0).to_bits(), lean::quarter);
                assert_eq!((MIN / 8.0).to_bits(), lean::eighth);
            }

            #[test]
            fn extreme_safe_weights() {
                // Smallest N and largest T covered by topic_normal. A raw
                // score one step above -N gives the smallest positive numerator.
                let n = 2.0_f64.powi(-478);
                let t = 2.0_f64.powi(478);
                let w = ValueModelWeights {
                    favorite: t,
                    report: -n,
                    ..Default::default()
                };
                assert_eq!(w.offset_negative_sum(), n);
                assert_eq!(w.offset_total_sum(), t);
                let score = offset_score(-n.next_down(), &w);
                let cuts = PostFusionMultiplier { author_diversity: 0.25, oon: 0.5 };
                assert!(cuts.apply(score) >= f64::MIN_POSITIVE);
            }

            #[test]
            fn topic_fresh_and_injected() {
                let w = weights_from_params(&Params, 1);
                $(let w = ValueModelWeights { $switch: true, ..w };)?
                assert!(w.enable_author_diversity && w.oon_rescore_in_network_replies_retweets);
                assert_eq!((w.author_diversity_decay, w.author_diversity_floor), (0.5, 0.25));
                assert_eq!(TopicOonWeightFactor, 0.5);
                // Topic requests use the single factor, no separate class factors.
                let ctx = QueryScoringContext {
                    effective_oon_weight: TopicOonWeightFactor,
                    ..Default::default()
                };
                for improved in [false, true] {
                    let active = [improved, true, true];
                    let mut posts = [0, 1, 2].map(|i| CandidateScoringInputs {
                        author_id: 1,
                        in_network: Some(true),
                        is_reply: i != 2,
                        phoenix_scores: PhoenixScores {
                            not_interested_score: Some(1.0),
                            block_author_score: Some(1.0),
                            mute_author_score: Some(1.0),
                            report_score: Some(1.0),
                            not_dwelled_score: Some(1.0),
                            // All synthetic probabilities fit in f32. The 25 × 2⁻⁴⁹
                            // term moves the raw sum one representable step above -n.
                            post_video_score: Some(if active[i] { 2.0_f64.powi(-49) } else { 0.0 }),
                            ..Default::default()
                        },
                        ..Default::default()
                    });
                    let fresh = compute_value_scores(&w, &ctx, &posts);
                    assert_eq!(fresh.weighted, active.map(|on| if on { MIN } else { 0.0 }));
                    for (&score, on) in fresh.scores.iter().zip(active) {
                        if on {
                            assert!(score.is_normal() && score >= MIN / 8.0);
                        }
                    }
                    let expected = MIN * if improved { 0.5 } else { 0.625 };
                    $(let expected = if w.$switch { MIN } else { expected };)?
                    assert_eq!(fresh.scores.iter().copied().fold(0.0, f64::max), expected);

                    // Artificial configuration only. With the favorite head absent,
                    // its weight changes the denominator but leaves the raw sum alone.
                    let mut extreme = w.clone();
                    extreme.favorite = f64::from_bits(2043 << 52); // 2^1020
                    let tiny = compute_value_scores(&extreme, &ctx, &posts);
                    assert_eq!(tiny.weighted, active.map(|on| if on { TINY } else { 0.0 }));
                    assert_eq!(tiny.scores, [0.0, 0.0, if improved { 0.0 } else { TINY }]);

                    // Bypass the offset by supplying precomputed scores directly.
                    for (post, &value) in posts.iter_mut().zip(&tiny.weighted) {
                        post.weighted_score = Some(value);
                    }
                    let direct = compute_value_scores(&w, &ctx, &posts);
                    assert_eq!(direct, tiny);
                }
            }
        }
    };
}

check_scorer!(original, published);
check_scorer!(proposal, changed, author_diversity_exempt_best_post);
