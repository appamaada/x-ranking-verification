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
mod proposed {
    include!("proposed/xai-value-model/scoring.rs");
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
}

// Minimal service data types. The query contains no video carousel, and all
// candidates have an explicit allow verdict and no video or ancillary removals.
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
enum Rule {
    Published,
    Swap,
}
#[derive(Clone, Copy)]
struct Tweet {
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
        author,
        id,
        parent,
        base,
    }
}
fn name(id: u64) -> &'static str {
    match id {
        S => "Sacha",
        A => "Ada",
        B => "Bob",
        SR => "Sacha-reply",
        AR => "Ada-reply",
        _ => unreachable!(),
    }
}
fn ids(posts: &[Post]) -> Vec<u64> {
    posts.iter().map(|p| p.tweet_id).collect()
}
fn show(posts: &[Post]) -> String {
    posts
        .iter()
        .map(|p| format!("{} {:.8}", name(p.tweet_id), p.score.unwrap()))
        .collect::<Vec<_>>()
        .join(" > ")
}
fn distinct_top_two(posts: &[Post]) -> usize {
    posts
        .iter()
        .take(2)
        .map(|p| p.author_id)
        .collect::<std::collections::BTreeSet<_>>()
        .len()
}
fn best(posts: &[Post]) -> (usize, f64) {
    let (i, p) = posts
        .iter()
        .enumerate()
        .find(|(_, p)| p.author_id == SACHA)
        .unwrap();
    (i + 1, p.score.unwrap())
}

struct Output {
    selected: Vec<Post>,
    survivors: Vec<Post>,
}
fn replay(tweets: &[Tweet], input: Input, rule: Rule, trace: bool) -> Output {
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
    let w = default_weights();
    let ctx = QueryScoringContext {
        effective_oon_weight: 0.75,
        ..Default::default()
    };
    let (weighted, scores) = match rule {
        Rule::Published => {
            let v = published::compute_value_scores(&w, &ctx, &candidates);
            (v.weighted, v.scores)
        }
        Rule::Swap => {
            let v = proposed::compute_value_scores(&w, &ctx, &candidates);
            (v.weighted, v.scores)
        }
    };
    assert_eq!(scores.len(), tweets.len());
    for (t, s) in tweets.iter().zip(weighted) {
        let expected = match input {
            Input::Cached => t.base,
            Input::Prediction => 5.0 * (t.base / 100.0) + 0.001,
        };
        assert!((s - expected).abs() < 1e-12);
    }
    let posts = tweets
        .iter()
        .zip(scores)
        .map(|(t, score)| Post {
            tweet_id: t.id,
            author_id: t.author,
            score: Some(score),
            ancestors: t.parent.into_iter().collect(),
            visibility_action: Some(models::Action::Allow),
            drop_ancillary_posts: Some(false),
            ancestor_has_video: Some(false),
            ..Default::default()
        })
        .collect();
    let q = ScoredPostsQuery::default();
    let result = top::TopKScoreSelector.select(&q, posts);
    assert!(result.non_selected.is_empty());
    let selected = result.selected;
    assert_eq!(selected.len(), tweets.len());
    assert!(selected.windows(2).all(|p| p[0].score > p[1].score));
    let mut before = selected.clone();
    let preceding: [&dyn Filter<ScoredPostsQuery, Post>; 3] = [
        &vf::VFFilter,
        &ancillary::AncillaryVFFilter,
        &video::AncestorVideoFilter,
    ];
    for filter in preceding {
        if filter.enable(&q) {
            let result = filter.filter(&q, before);
            assert!(result.removed.is_empty());
            before = result.kept;
        }
    }
    assert_eq!(ids(&before), ids(&selected));
    let filter = dedup::DedupConversationFilter;
    assert!(filter.enable(&q));
    let result = filter.filter(&q, before);
    assert_eq!(result.removed.len(), 1);
    let survivors = result.kept;
    if trace {
        println!("  {rule:?} | before dedup  {}", show(&selected));
        println!(
            "            after dedup   {}  (removed {})",
            show(&survivors),
            name(result.removed[0].tweet_id)
        );
    }
    Output {
        selected,
        survivors,
    }
}

// Each counterexample is strict. Check all candidate input permutations.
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

fn author_count(input: Input, ada: f64) {
    println!(
        "\nAuthor count | {input:?} | Sacha replies in another thread (9), Sacha original (8), Ada replies to Sacha ({ada})"
    );
    let mut posts = [
        tweet(SACHA, SR, Some(50), 9.),
        tweet(SACHA, S, None, 8.),
        tweet(ADA, AR, Some(S), ada),
    ];
    let mut checks = 0;
    permute(&mut posts, 0, &mut |ps| {
        let old = replay(ps, input, Rule::Published, checks == 0);
        let new = replay(ps, input, Rule::Swap, checks == 0);
        assert_eq!(ids(&old.selected), [SR, AR, S]);
        assert_eq!(ids(&new.selected), [S, AR, SR]);
        assert_eq!(ids(&old.survivors), [SR, AR]);
        assert_eq!(ids(&new.survivors), [S, SR]);
        assert_eq!(
            (
                distinct_top_two(&old.selected),
                distinct_top_two(&new.selected)
            ),
            (2, 2)
        );
        assert_eq!(
            (
                distinct_top_two(&old.survivors),
                distinct_top_two(&new.survivors)
            ),
            (2, 1)
        );
        checks += 1;
    });
    assert_eq!(checks, 6);
    println!(
        "  Top-two authors, published -> swap: 2 -> 2 before dedup, 2 -> 1 after. All {checks} input orders passed."
    );
}

fn rank(input: Input, low: f64, high: f64) {
    println!(
        "\nBest rank | {input:?} | Ada (9), Sacha (8), Bob (7), Sacha replies to Ada ({low} -> {high})"
    );
    let mut posts = [
        tweet(ADA, A, None, 9.),
        tweet(SACHA, S, None, 8.),
        tweet(BOB, B, None, 7.),
        tweet(SACHA, SR, Some(A), low),
    ];
    let mut checks = 0;
    permute(&mut posts, 0, &mut |ps| {
        let mut raised = ps.to_vec();
        raised.iter_mut().find(|t| t.id == SR).unwrap().base = high;
        let before = replay(ps, input, Rule::Swap, checks == 0);
        let after = replay(&raised, input, Rule::Swap, checks == 0);
        assert_eq!(ids(&before.selected), [A, S, B, SR]);
        assert_eq!(ids(&after.selected), [A, SR, B, S]);
        assert_eq!(ids(&before.survivors), [A, S, B]);
        assert_eq!(ids(&after.survivors), [A, B, S]);
        let (r1, s1) = best(&before.selected);
        let (r2, s2) = best(&after.selected);
        assert_eq!((r1, r2), (2, 2));
        assert!(s1 < s2);
        let (r1, s1) = best(&before.survivors);
        let (r2, s2) = best(&after.survivors);
        assert_eq!((r1, r2), (2, 3));
        assert!(s1 > s2);
        checks += 1;
    });
    assert_eq!(checks, 24);
    println!(
        "  Best Sacha rank, low -> high: 2 -> 2 before dedup, 2 -> 3 after. All {checks} input orders passed."
    );
}

fn main() {
    assert_eq!(params::TOP_K_CANDIDATES_TO_SELECT, 50);
    println!(
        "Cached uses base scores. Prediction uses the numbers as percentages of predicted reader replies."
    );
    for input in [Input::Cached, Input::Prediction] {
        author_count(input, 7.);
        rank(input, 10., 11.);
        author_count(input, 8.);
        rank(input, 10.6, 10.7);
    }
    println!("\nPASS: 8 scenarios, 120 paired comparisons across all input permutations.");
}
