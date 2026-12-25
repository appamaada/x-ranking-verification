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
const BOB: u64 = 3;
const S: u64 = 100;
const A: u64 = 200;
const B: u64 = 300;
const SR: u64 = 401;
const AR: u64 = 402;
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
                B => "Bob",
                SR => "Sacha-reply",
                AR => "Ada-reply",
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
// The utility is ours. Only the candidate scorer, gates and conversation
// filter above are drawn from the published components.
fn one(input: Input, raw: f64, extra: usize) -> usize {
    let q = ScoredPostsQuery::default();
    let mut focal = [
        tweet(SACHA, S, None, 56.),
        tweet(ADA, AR, Some(S), 60.),
        tweet(SACHA, SR, Some(50), raw),
    ];
    let mut checks = 0;
    permute(&mut focal, 0, &mut |ps| {
        let mut batch = ps.to_vec();
        // Singleton authors on fresh threads. Their positive value is common to both full pages.
        for j in 0..extra {
            let uid = 1000 + j as u64;
            batch.push(tweet(uid, uid, None, 1. + (j as f64) / 10.));
        }
        let plain = score(&batch, input, false);
        let get = |id| {
            plain
                .iter()
                .find(|p| p.tweet_id == id)
                .unwrap()
                .score
                .unwrap()
        };
        let (x, a, y) = (get(S), get(AR), get(SR));
        let both = x.max(y) + 0.625 * x.min(y);
        let split = a + y;
        let published = score(&batch, input, true);
        let pool = top::TopKScoreSelector.select(&q, published).selected;
        assert_eq!(pool.len(), batch.len());
        let pool = eligible(&q, pool);
        assert!(dedup::DedupConversationFilter.enable(&q));
        let mut out = dedup::DedupConversationFilter.filter(&q, pool.clone());
        assert_eq!(out.removed.len(), 1);
        out.kept.truncate(params::RESULT_SIZE);
        assert_eq!(out.kept.len(), 2 + extra);
        let before = if raw < 56. { [S, AR, SR] } else { [SR, AR, S] };
        let expected = if raw < 56. { [S, SR] } else { [SR, AR] };
        assert_eq!(ids(&pool[..3]), before);
        assert_eq!(ids(&out.kept[..2]), expected);
        assert_eq!(dedup::thread(&pool[0]), if raw < 56. { S } else { 50 });
        assert_eq!(dedup::thread(&pool[1]), S);
        assert_eq!(dedup::thread(&pool[2]), if raw < 56. { 50 } else { S });
        assert_eq!(both > split, raw == 32.);
        assert_ne!(both, split);
        if matches!(input, Input::Cached) {
            assert_eq!(x, 56.);
            assert_eq!(a, 45.);
            assert_eq!(y, raw * 0.75);
            let want = if raw == 32. {
                (71., 69.)
            } else if raw == 48. {
                (78.5, 81.)
            } else {
                (86., 93.)
            };
            assert_eq!((both, split), want);
        }
        if checks == 0 && extra == 0 {
            println!(
                "\n{input:?}, Sacha reply input {raw}\n  Entering conversation filter: {}\n  Returned: {}",
                show(&pool),
                show(&out.kept)
            );
            println!("  Page value with two Sacha tweets {both:.8}, with Ada {split:.8}.");
        }
        checks += 1;
    });
    assert_eq!(checks, 6);
    checks
}
// Here every tweet is a reply. We use 3/4 of the standalone points of
// Proof.Homogeneous as a common unit conversion in cached mode, so all
// synthetic percentages are <= 100 in fresh prediction mode.
fn homogeneous(input: Input, raised: bool) -> usize {
    let q = ScoredPostsQuery::default();
    let z = 403;
    let mut focal = [
        tweet(SACHA, S, Some(10), 56.),
        tweet(ADA, AR, Some(10), 45.),
        tweet(SACHA, SR, Some(20), if raised { 48. } else { 24. }),
        tweet(BOB, B, Some(30), 100.),
        tweet(SACHA, z, Some(30), if raised { 64. } else { 20. }),
    ];
    let mut n = 0;
    permute(&mut focal, 0, &mut |ps| {
        let scored = score(ps, input, true);
        let pool = eligible(&q, top::TopKScoreSelector.select(&q, scored).selected);
        let out = dedup::DedupConversationFilter.filter(&q, pool.clone());
        assert_eq!(
            ids(&pool),
            if raised {
                [B, z, AR, S, SR]
            } else {
                [B, S, AR, SR, z]
            }
        );
        assert_eq!(
            ids(&out.kept),
            if raised { [B, AR, SR] } else { [B, S, SR] }
        );
        let plain = score(ps, input, false);
        let get = |id| {
            plain
                .iter()
                .find(|p| p.tweet_id == id)
                .unwrap()
                .score
                .unwrap()
        };
        let (x, a, y, b, h) = (get(S), get(AR), get(SR), get(B), get(z));
        let mut mine = [x, y, h];
        mine.sort_by(|x, y| y.total_cmp(x));
        let pages = [
            b + x + 0.625 * y,
            b + a + y,
            mine[0] + 0.625 * mine[1] + 0.4375 * mine[2],
            a + y.max(h) + 0.625 * y.min(h),
        ];
        let best = if raised { 1 } else { 0 };
        assert!(
            pages
                .iter()
                .enumerate()
                .all(|(i, &v)| i == best || v < pages[best])
        );
        if n == 0 {
            println!(
                "All replies, {input:?}, raised={raised}, returned IDs {:?}, four utilities {pages:.6?}",
                ids(&out.kept)
            );
        }
        n += 1;
    });
    assert_eq!(n, 120);
    n
}

fn independent(input: Input) -> usize {
    let q = ScoredPostsQuery::default();
    let mut focal = [
        tweet(SACHA, S, None, 8.),
        tweet(ADA, A, None, 7.),
        tweet(SACHA, SR, Some(50), 8.1),
    ];
    let mut n = 0;
    permute(&mut focal, 0, &mut |ps| {
        let mut batch = ps.to_vec();
        // Keep only two places available to these three tweets at the 35-post cap.
        for j in 0..33 {
            batch.push(tweet(1000 + j, 1000 + j, None, 10. + (j as f64) / 10.));
        }
        let scored = score(&batch, input, true);
        let pool = eligible(&q, top::TopKScoreSelector.select(&q, scored).selected);
        let mut out = dedup::DedupConversationFilter.filter(&q, pool);
        assert!(out.removed.is_empty());
        out.kept.truncate(params::RESULT_SIZE);
        assert_eq!(ids(&out.kept[33..]), [A, SR]);
        let plain = score(&batch, input, false);
        let get = |id| {
            plain
                .iter()
                .find(|p| p.tweet_id == id)
                .unwrap()
                .score
                .unwrap()
        };
        let (x, a, y) = (get(S), get(A), get(SR));
        assert!(x > y && a > y * 0.625);
        if matches!(input, Input::Cached) {
            assert_eq!(x + a, 15.);
            assert!((a + y - 13.075).abs() < 1e-10);
        }
        if n == 0 {
            println!(
                "Independent threads, {input:?}. Last two published IDs {:?}, focal utility {:.6}, achievable {:.6}.",
                ids(&out.kept[33..]),
                a + y,
                x + a
            );
        }
        n += 1;
    });
    assert_eq!(n, 6);
    n
}

fn main() {
    assert_eq!(params::RESULT_SIZE, 35);
    assert_eq!(params::TOP_K_CANDIDATES_TO_SELECT, 50);
    let mut n = 0;
    for input in [Input::Cached, Input::Prediction] {
        for raw in [32., 48., 64.] {
            for extra in [0, 33] {
                n += one(input, raw, extra);
            }
        }
    }
    println!(
        "\n{n} checks passed, covering all six focal input orders both alone and on 35-post pages. Cached scores and fresh synthetic predictions both passed."
    );

    let mut m = 0;
    for input in [Input::Cached, Input::Prediction] {
        for raised in [false, true] {
            m += homogeneous(input, raised);
        }
    }
    println!("{m} extra all-reply checks passed. All 120 permutations agreed in each case.");

    let r = independent(Input::Cached) + independent(Input::Prediction);
    println!(
        "{r} extra independent-thread checks passed. Total checks: {}.",
        n + m + r
    );
}
