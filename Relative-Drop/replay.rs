// Service-free experiment. replay.sh exports pinned source files into an isolated directory.
#![allow(dead_code)]
extern crate self as xai_candidate_pipeline;
extern crate self as xai_visibility_filtering;

mod inputs {
    include!("xai-value-model/inputs.rs");
}
mod phoenix_scores {
    include!("xai-value-model/phoenix_scores.rs");
}
mod weights {
    include!("xai-value-model/weights.rs");
}
mod published {
    include!("xai-value-model/scoring.rs");
}
include!("defaults.rs");
mod selector {
    include!("selector.rs");
}
mod filter {
    include!("filter.rs");
}
mod top {
    include!("home-mixer/selectors/top_k_score_selector.rs");
}
mod vf {
    include!("home-mixer/filters/vf_filter.rs");
}
mod ancillary {
    include!("home-mixer/filters/ancillary_vf_filter.rs");
}
mod video {
    include!("home-mixer/filters/ancestor_video_filter.rs");
}
mod dedup {
    include!("home-mixer/filters/dedup_conversation_filter.rs");
    pub fn thread(c: &PostCandidate) -> u64 {
        get_conversation_id(c)
    }
}

// Minimal service data types. No video carousel. Eligibility comes from explicit fixture verdicts.
mod params {
    include!("limit.rs");
    pub struct VideoCarouselExtraCandidates;
    #[derive(Default)]
    pub struct Params;
    impl Params {
        pub fn get(&self, _: VideoCarouselExtraCandidates) -> usize {
            unreachable!()
        }
    }
}
mod models {
    #[derive(Clone, Copy)]
    pub enum Action {
        Allow,
        Interstitial,
        Avoid,
        Downrank,
        Drop(()),
        Tombstone,
        NotEvaluated,
    }
    pub mod query {
        #[derive(Default)]
        pub struct ScoredPostsQuery {
            pub params: crate::params::Params,
            pub seen_carousel_video_ids: (),
            pub exclude_videos: bool,
        }
    }
    pub mod candidate {
        #[derive(Clone, Default)]
        pub struct PostCandidate {
            pub tweet_id: u64,
            pub author_id: u64,
            pub ancestors: Vec<u64>,
            pub retweeted_tweet_id: Option<u64>,
            pub score: Option<f64>,
            pub carousel_only: bool,
            pub visibility_action: Option<super::Action>,
            pub drop_ancillary_posts: Option<bool>,
            pub ancestor_has_video: Option<bool>,
        }
        pub trait CandidateHelpers {
            fn get_original_tweet_id(&self) -> u64;
        }
        include!("helper.rs");
    }
}
mod util {
    pub mod video_carousel {
        use crate::models::{candidate::PostCandidate, query::ScoredPostsQuery};
        pub fn moe_source_is_carousel_only(_: &ScoredPostsQuery) -> bool {
            false
        }
        pub fn is_carousel_only(c: &PostCandidate, _: bool) -> bool {
            c.carousel_only
        }
        pub fn is_enabled(_: &ScoredPostsQuery) -> bool {
            false
        }
        pub struct CarouselScoring;
        impl CarouselScoring {
            pub fn from_query(_: &ScoredPostsQuery) -> Self {
                unreachable!()
            }
        }
        pub fn allowed_source(_: &ScoredPostsQuery) -> fn(&PostCandidate) -> bool {
            unreachable!()
        }
        pub fn top_videos_by_carousel_score<'a>(
            _: impl Iterator<Item = &'a PostCandidate>,
            _: usize,
            _: &CarouselScoring,
            _: &(),
        ) -> Vec<PostCandidate> {
            unreachable!()
        }
    }
}

use filter::Filter;
use inputs::{CandidateScoringInputs, QueryScoringContext};
use models::{candidate::PostCandidate as Post, query::ScoredPostsQuery};
use selector::Selector;

#[derive(Clone, Copy, Debug)]
enum Input {
    Cached,
    Prediction,
}
#[derive(Clone, Copy, Debug)]
struct Tweet {
    drop: DropKind,
    author: u64,
    id: u64,
    parent: Option<u64>,
    base: f64,
}
const SACHA: u64 = 1;
const ADA: u64 = 2;
const DAN: u64 = 3;
const S: u64 = 100;
const A: u64 = 200;
const B: u64 = 300;
const SR: u64 = 401;
const AR: u64 = 402;
const DR: u64 = 403;
fn tweet(author: u64, id: u64, parent: Option<u64>, base: f64) -> Tweet {
    Tweet {
        drop: DropKind::None,
        author,
        id,
        parent,
        base,
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum DropKind {
    None,
    Visibility,
    Ancillary,
    Video,
}
fn ids(posts: &[Post]) -> Vec<u64> {
    posts.iter().map(|p| p.tweet_id).collect()
}
fn show(posts: &[Post]) -> String {
    posts
        .iter()
        .map(|p| {
            let name = match p.tweet_id {
                S => "Sacha",
                A => "Ada",
                B => "Dan",
                SR => "Sacha-reply",
                AR => "Ada-reply",
                DR => "Dan-reply",
                _ => "other",
            };
            format!("{name} {:.8}", p.score.unwrap())
        })
        .collect::<Vec<_>>()
        .join(" -> ")
}
fn score(tweets: &[Tweet], input: Input, diversity: bool) -> Vec<Post> {
    let candidates: Vec<_> = tweets
        .iter()
        .map(|t| {
            let mut c = CandidateScoringInputs {
                author_id: t.author,
                in_network: Some(true),
                is_reply: t.parent.is_some(),
                ..Default::default()
            };
            match input {
                Input::Cached => c.weighted_score = Some(t.base),
                Input::Prediction => c.phoenix_scores.reply_score = Some(t.base / 100.0),
            }
            c
        })
        .collect();
    let mut w = default_weights();
    let ctx = QueryScoringContext {
        effective_oon_weight: 0.75,
        ..Default::default()
    };
    w.enable_author_diversity = diversity;
    let v = published::compute_value_scores(&w, &ctx, &candidates);
    let (weighted, scores) = (v.weighted, v.scores);
    assert_eq!(scores.len(), tweets.len());
    assert_eq!(weighted.len(), tweets.len());
    for (t, s) in tweets.iter().zip(weighted) {
        let expected = match input {
            Input::Cached => t.base,
            Input::Prediction => 5.0 * (t.base / 100.0) + 0.001,
        };
        assert!((s - expected).abs() < 1e-12);
    }
    tweets
        .iter()
        .zip(scores)
        .map(|(t, score)| Post {
            tweet_id: t.id,
            author_id: t.author,
            score: Some(score),
            ancestors: t.parent.into_iter().collect(),
            visibility_action: Some(if t.drop == DropKind::Visibility {
                models::Action::Drop(())
            } else {
                models::Action::Allow
            }),
            drop_ancillary_posts: Some(t.drop == DropKind::Ancillary),
            ancestor_has_video: Some(t.drop == DropKind::Video),
            ..Default::default()
        })
        .collect()
}

fn eligible(q: &ScoredPostsQuery, mut posts: Vec<Post>) -> Vec<Post> {
    let filters: [&dyn Filter<ScoredPostsQuery, Post>; 3] = [
        &vf::VFFilter,
        &ancillary::AncillaryVFFilter,
        &video::AncestorVideoFilter,
    ];
    for filter in filters {
        if filter.enable(q) {
            posts = filter.filter(q, posts).kept;
        }
    }
    posts
}
fn permute(xs: &mut [Tweet], n: usize, check: &mut impl FnMut(&[Tweet])) {
    if n == xs.len() {
        check(xs);
        return;
    }
    for i in n..xs.len() {
        xs.swap(n, i);
        permute(xs, n + 1, check);
        xs.swap(n, i);
    }
}
fn run(input: Input, batch: &[Tweet]) -> Vec<Post> {
    let q = ScoredPostsQuery::default();
    let pool = top::TopKScoreSelector
        .select(&q, score(batch, input, true))
        .selected;
    assert_eq!(pool.len(), batch.len());
    let pool = eligible(&q, pool);
    let mut out = dedup::DedupConversationFilter.filter(&q, pool);
    out.kept.truncate(params::RESULT_SIZE);
    out.kept
}
fn main() {
    assert_eq!(params::RESULT_SIZE, 35);
    assert_eq!(params::TOP_K_CANDIDATES_TO_SELECT, 50);
    let mut checks = 0;
    for input in [Input::Cached, Input::Prediction] {
        for (label, y, z, ids_wanted) in [
            ("P", 32., 48., [S, B]),
            ("Q", 60., 40., [AR, B]),
            ("M", 60., 48., [AR, SR]),
            ("T", 68., 48., [AR, SR]),
        ] {
            let mut focal = [
                tweet(SACHA, S, None, 56.),
                tweet(ADA, AR, Some(S), 72.),
                tweet(DAN, DR, Some(S), z),
                tweet(DAN, B, None, 47.),
                tweet(SACHA, SR, Some(B), y),
            ];
            for extra in [0, 33] {
                let mut n = 0;
                permute(&mut focal, 0, &mut |ps| {
                    let mut batch = ps.to_vec();
                    for j in 0..extra {
                        batch.push(tweet(1000 + j, 1000 + j, None, 1. + (j as f64) / 10.));
                    }
                    let out = run(input, &batch);
                    assert_eq!(out.len(), 2 + extra as usize);
                    assert_eq!(ids(&out[..2]), ids_wanted);
                    let standalone = score(&batch, input, false);
                    let g = |id| {
                        standalone
                            .iter()
                            .find(|p| p.tweet_id == id)
                            .unwrap()
                            .score
                            .unwrap()
                    };
                    let (x, a, z, b, y) = (g(S), g(AR), g(DR), g(B), g(SR));
                    // All six pair values, with the repeat discount applied only to actual repeats.
                    let v = [x + b, x + 0.625 * y, a + b, a + y, b + 0.625 * z, z + y];
                    assert!(x > y && b > z);
                    match label {
                        "P" => assert!(v[1..].iter().all(|&q| q < v[0])),
                        "Q" => assert!(v[1] < v[2] && v[3] < v[2]),
                        "M" => assert!(v[5] < v[3] && v[0] > v[3]),
                        "T" => assert!(v.iter().enumerate().all(|(i, &q)| i == 3 || q < v[3])),
                        _ => unreachable!(),
                    }
                    if n == 0 && extra == 0 {
                        println!(
                            "{label} {input:?} | adjusted winners {} | page values SD SS AD AS DD DS {v:.6?}",
                            show(&out)
                        );
                    }
                    n += 1;
                });
                assert_eq!(n, 120);
                checks += n;
            }
        }
        let mut focal = [
            tweet(SACHA, S, None, 56.),
            tweet(ADA, AR, Some(S), 48.),
            tweet(SACHA, SR, Some(50), 60.),
        ];
        permute(&mut focal, 0, &mut |ps| {
            let out = run(input, ps);
            assert_eq!(ids(&out), [SR, AR]);
            let standalone = score(ps, input, false);
            let g = |id| {
                standalone
                    .iter()
                    .find(|p| p.tweet_id == id)
                    .unwrap()
                    .score
                    .unwrap()
            };
            assert!(g(S) + 0.625 * g(SR) > g(SR) + g(AR));
            if matches!(input, Input::Cached) {
                assert_eq!(g(SR) + g(AR), 81.);
                assert_eq!(g(S) + 0.625 * g(SR), 84.125);
            }
            checks += 1;
        });
    }
    for input in [Input::Cached, Input::Prediction] {
        let mut focal = [
            tweet(SACHA, S, None, 56.),
            tweet(ADA, AR, Some(S), 48.),
            tweet(SACHA, SR, Some(50), 60.),
            tweet(0, 200, None, 72.),
        ];
        permute(&mut focal, 0, &mut |ps| {
            let out = run(input, ps);
            assert_eq!(ids(&out), [200, SR, AR]);
            let standalone = score(ps, input, false);
            let g = |id| {
                standalone
                    .iter()
                    .find(|p| p.tweet_id == id)
                    .unwrap()
                    .score
                    .unwrap()
            };
            assert!(g(S) + 0.625 * g(SR) > g(SR) + g(AR));
            if matches!(input, Input::Cached) {
                assert_eq!(g(200) + g(SR) + g(AR), 153.);
                assert_eq!(g(200) + g(S) + 0.625 * g(SR), 156.125);
            }
            checks += 1;
        });
    }
    assert_eq!(checks, 1980);
    println!("Passed 1920 five-tweet checks, 12 two-place and 48 three-place diversity checks.");
}
