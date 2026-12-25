// Service-free experiment. replay.sh exports pinned source files into an isolated directory.
#![allow(dead_code)]
extern crate self as xai_candidate_pipeline;
extern crate self as xai_visibility_filtering;

mod choice;
mod deferred;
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
enum Rule {
    Published,
    Swap,
    Choice,
    CutThenChoice,
}
#[derive(Clone, Copy)]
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
fn distinct(posts: &[Post], k: usize) -> usize {
    posts
        .iter()
        .take(k)
        .map(|p| p.author_id)
        .collect::<std::collections::BTreeSet<_>>()
        .len()
}
fn first(posts: &[Post]) -> Option<usize> {
    posts
        .iter()
        .position(|p| p.author_id == SACHA)
        .map(|i| i + 1)
}

fn score(tweets: &[Tweet], input: Input, rule: Rule) -> Vec<Post> {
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
    let (weighted, scores) = match rule {
        Rule::Swap => {
            let v = proposed::compute_value_scores(&w, &ctx, &candidates);
            (v.weighted, v.scores)
        }
        _ => {
            if matches!(rule, Rule::Choice | Rule::CutThenChoice) {
                w.enable_author_diversity = false;
            }
            let v = published::compute_value_scores(&w, &ctx, &candidates);
            (v.weighted, v.scores)
        }
    };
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
fn options(posts: &[Post]) -> Vec<choice::Tweet> {
    posts
        .iter()
        .map(|p| choice::Tweet {
            id: p.tweet_id,
            author: p.author_id,
            thread: dedup::thread(p),
            score: p.score.unwrap(),
        })
        .collect()
}
fn choose(posts: Vec<Post>) -> Vec<Post> {
    let chosen = choice::select(&options(&posts), params::RESULT_SIZE);
    assert!(chosen.len() <= params::RESULT_SIZE);
    chosen
        .into_iter()
        .map(|t| {
            let p = posts
                .iter()
                .find(|p| p.tweet_id == t.id)
                .expect("selection must be eligible");
            assert_eq!(
                (p.author_id, dedup::thread(p), p.score.unwrap()),
                (t.author, t.thread, t.score)
            );
            p.clone()
        })
        .collect()
}

struct ResultPage {
    before: Vec<Post>,
    page: Vec<Post>,
}
fn replay(ts: &[Tweet], input: Input, rule: Rule, trace: bool) -> ResultPage {
    let q = ScoredPostsQuery {
        exclude_videos: ts.iter().any(|t| t.drop == DropKind::Video),
        ..Default::default()
    };
    let all = score(ts, input, rule);
    // Keep the 50-candidate gate for the legacy controls and for a deliberately flawed variant.
    let pool = match rule {
        Rule::Choice => all,
        _ => top::TopKScoreSelector.select(&q, all).selected,
    };
    // Check the provisional winners through the very same X filters. No
    // service is contacted. Precomputed fixture actions are immutable here.
    let lazy = matches!(rule, Rule::Choice).then(|| {
        deferred::select_deferred(&options(&pool), params::RESULT_SIZE, |pending| {
            let batch: Vec<_> = pool
                .iter()
                .filter(|x| pending.contains(&x.tweet_id))
                .cloned()
                .collect();
            let pass = ids(&eligible(&q, batch));
            Ok::<_, ()>(
                pending
                    .iter()
                    .map(|&id| {
                        (
                            id,
                            if pass.contains(&id) {
                                deferred::Verdict::Allow
                            } else {
                                deferred::Verdict::Deny
                            },
                        )
                    })
                    .collect(),
            )
        })
        .unwrap()
    });
    let allowed = eligible(&q, pool);
    let matching = matches!(rule, Rule::Choice | Rule::CutThenChoice);
    let before = if matching { choose(allowed) } else { allowed };
    if let Some(page) = lazy {
        assert_eq!(
            ids(&before),
            page.tweets.iter().map(|x| x.id).collect::<Vec<_>>()
        );
        if trace {
            println!(
                "  Deferred check matched all ordered IDs ({} checks, {} batch requests).",
                page.cost.checked, page.cost.batches
            );
        }
    }
    let filter = dedup::DedupConversationFilter;
    assert!(filter.enable(&q));
    let mut result = filter.filter(&q, before.clone());
    if matching {
        assert!(result.removed.is_empty());
        assert_eq!(ids(&before), ids(&result.kept));
    }
    result.kept.truncate(params::RESULT_SIZE);
    assert!(result.kept.iter().all(|p| {
        ts.iter()
            .any(|t| t.id == p.tweet_id && t.drop == DropKind::None)
    }));
    if trace {
        println!(
            "  {rule:?} | entering conversation filter: {}",
            show(&before)
        );
        println!("            returned: {}", show(&result.kept));
    }
    ResultPage {
        before,
        page: result.kept,
    }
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
fn count_case(input: Input, ada: f64) -> usize {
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
        let published = replay(ps, input, Rule::Published, checks == 0);
        let swap = replay(ps, input, Rule::Swap, checks == 0);
        let choice = replay(ps, input, Rule::Choice, checks == 0);
        assert_eq!(ids(&published.before), [SR, AR, S]);
        assert_eq!(ids(&swap.before), [S, AR, SR]);
        assert_eq!(ids(&published.page), [SR, AR]);
        assert_eq!(ids(&swap.page), [S, SR]);
        assert_eq!(ids(&choice.page), [SR, AR]);
        assert_eq!(
            (
                distinct(&published.page, 2),
                distinct(&swap.page, 2),
                distinct(&choice.page, 2)
            ),
            (2, 1, 2)
        );
        checks += 1;
    });
    println!(
        "  Authors in first two: published 2, swap 1, choice 2. All {checks} input orders passed."
    );
    assert_eq!(checks, 6);
    checks
}
fn rank_case(input: Input, lo: f64, hi: f64) -> usize {
    println!(
        "\nBest rank | {input:?} | Ada (9), Sacha (8), Bob (7), Sacha replies to Ada ({lo} -> {hi})"
    );
    let mut posts = [
        tweet(ADA, A, None, 9.),
        tweet(SACHA, S, None, 8.),
        tweet(BOB, B, None, 7.),
        tweet(SACHA, SR, Some(A), lo),
    ];
    let mut checks = 0;
    permute(&mut posts, 0, &mut |ps| {
        let mut up = ps.to_vec();
        up.iter_mut().find(|p| p.id == SR).unwrap().base = hi;
        for rule in [Rule::Published, Rule::Swap, Rule::Choice] {
            let a = replay(ps, input, rule, checks == 0);
            let b = replay(&up, input, rule, checks == 0);
            match rule {
                Rule::Published => {
                    assert_eq!(ids(&a.page), [A, B, S]);
                    assert_eq!(ids(&b.page), [A, B, S]);
                }
                Rule::Swap => {
                    assert_eq!(ids(&a.page), [A, S, B]);
                    assert_eq!(ids(&b.page), [A, B, S]);
                    assert_eq!((first(&a.before), first(&b.before)), (Some(2), Some(2)));
                }
                Rule::Choice => {
                    assert_eq!(ids(&a.page), [A, S, B]);
                    assert_eq!(ids(&b.page), [A, S, B]);
                    assert_eq!(a.page[1].score, b.page[1].score);
                }
                Rule::CutThenChoice => unreachable!(),
            }
        }
        checks += 1;
    });
    assert_eq!(checks, 24);
    println!(
        "  Sacha's best rank: published 3 -> 3, swap 2 -> 3, choice 2 -> 2. All {checks} input orders passed."
    );
    checks
}
fn crossover(input: Input) -> usize {
    println!(
        "\nOriginal crossover | {input:?} | Sacha reply (7.9 -> 8.1), Sacha original (8), Ada (7), separate threads"
    );
    let mut posts = [
        tweet(SACHA, SR, Some(50), 7.9),
        tweet(SACHA, S, None, 8.),
        tweet(ADA, A, None, 7.),
    ];
    let mut checks = 0;
    permute(&mut posts, 0, &mut |ps| {
        let mut up = ps.to_vec();
        up.iter_mut().find(|p| p.id == SR).unwrap().base = 8.1;
        for rule in [Rule::Published, Rule::Swap, Rule::Choice] {
            let a = replay(ps, input, rule, checks == 0);
            let b = replay(&up, input, rule, checks == 0);
            assert_eq!(ids(&a.page), [S, A, SR]);
            assert_eq!(
                ids(&b.page),
                if matches!(rule, Rule::Published) {
                    [A, SR, S]
                } else {
                    [S, A, SR]
                }
            );
        }
        checks += 1;
    });
    assert_eq!(checks, 6);
    println!(
        "  Sacha's best rank: published 1 -> 2, swap 1 -> 1, choice 1 -> 1. All {checks} input orders passed."
    );
    checks
}
fn resort(input: Input) -> usize {
    println!(
        "\nLater sort | {input:?} | Sacha original (10), Sacha reply (10), Ada original (7), separate threads"
    );
    let mut posts = [
        tweet(SACHA, S, None, 10.),
        tweet(SACHA, SR, Some(50), 10.),
        tweet(ADA, A, None, 7.),
    ];
    let mut checks = 0;
    permute(&mut posts, 0, &mut |ps| {
        let chosen = replay(ps, input, Rule::Choice, checks == 0).page;
        let sorted = top::TopKScoreSelector
            .select(&ScoredPostsQuery::default(), chosen.clone())
            .selected;
        assert_eq!(ids(&chosen), [S, A, SR]);
        assert_eq!(ids(&sorted), [S, SR, A]);
        assert_eq!((distinct(&chosen, 2), distinct(&sorted, 2)), (2, 1));
        if checks == 0 {
            println!("  After applying X's top-K again: {}", show(&sorted));
        }
        checks += 1;
    });
    assert_eq!(checks, 6);
    println!(
        "  Different authors in the first two: 2 -> 1 after sorting again. All {checks} input orders passed."
    );
    checks
}
fn gate_case(input: Input) -> usize {
    // At 51 eligible tweets, improving a reply can remove its author's only
    // other thread from the first 50. All 48 extra replies belong to Ada's thread.
    println!(
        "\nCandidate gate | {input:?} | One root (9), 48 other replies, Sacha original (8), Sacha replies to root (10 -> 11)"
    );
    let mut posts = vec![
        tweet(ADA, A, None, 9.),
        tweet(SACHA, S, None, 8.),
        tweet(SACHA, SR, Some(A), 10.),
    ];
    for i in 0..48 {
        posts.push(tweet(1000 + i, 1000 + i, Some(A), 11.50 + 0.01 * i as f64));
    }
    let mut up = posts.clone();
    up[2].base = 11.;
    let mut checks = 0;
    for _ in 0..2 {
        let gated_a = replay(&posts, input, Rule::CutThenChoice, false);
        let gated_b = replay(&up, input, Rule::CutThenChoice, false);
        assert_eq!(ids(&gated_a.page), [A, S]);
        assert_eq!(ids(&gated_b.page), [A]);
        let whole_a = replay(&posts, input, Rule::Choice, false);
        let whole_b = replay(&up, input, Rule::Choice, false);
        assert_eq!(ids(&whole_a.page), [A, S]);
        assert_eq!(ids(&whole_b.page), [A, S]);
        posts.reverse();
        up.reverse();
        checks += 1;
    }
    println!(
        "  First 50 by standalone score, then choice: Sacha 2 -> absent. All 51, then choice: 2 -> 2. Forward and reverse orders."
    );
    checks
}
fn blocked(input: Input) -> usize {
    println!(
        "\nEligibility and refill | {input:?} | 70 different authors and threads, first 20 excluded"
    );
    let mut posts: Vec<_> = (0..70)
        .map(|i| {
            let mut t = tweet(1000 + i, 1000 + i, None, 80. - i as f64);
            t.drop = if i < 8 {
                DropKind::Visibility
            } else if i < 14 {
                DropKind::Ancillary
            } else if i < 20 {
                DropKind::Video
            } else {
                DropKind::None
            };
            if t.drop == DropKind::Video {
                t.parent = Some(500 + i);
            }
            t
        })
        .collect();
    // Keep the six video replies in the same relative order as the original
    // tweets by raising just their input. All remain strictly above the other 50.
    for p in posts.iter_mut().filter(|p| p.drop == DropKind::Video) {
        p.base /= 0.75;
    }
    let mut checks = 0;
    for _ in 0..2 {
        for rule in [
            Rule::Published,
            Rule::Swap,
            Rule::CutThenChoice,
            Rule::Choice,
        ] {
            let result = replay(&posts, input, rule, false);
            let stop = if matches!(rule, Rule::Choice) {
                1055
            } else {
                1050
            };
            assert_eq!(ids(&result.page), (1020..stop).collect::<Vec<_>>());
        }
        posts.reverse();
        checks += 1;
    }
    println!(
        "  8 visibility, 6 ancillary and 6 video exclusions. Published, swap and pre-cut choice return 30. Full choice returns 35. Forward and reverse orders."
    );
    checks
}
fn crowd(input: Input) -> usize {
    println!(
        "\nOriginal crowd | {input:?} | Sacha's two tweets vs 100 other authors, one tweet each"
    );
    let mut posts = vec![tweet(SACHA, SR, Some(50), 7.9), tweet(SACHA, S, None, 8.)];
    for i in 0..100 {
        posts.push(tweet(1000 + i, 1000 + i, None, 7.));
    }
    let mut up = posts.clone();
    up[0].base = 8.1;
    let mut checks = 0;
    for _ in 0..2 {
        for rule in [Rule::Published, Rule::Swap, Rule::Choice] {
            let a = replay(&posts, input, rule, false);
            let b = replay(&up, input, rule, false);
            assert_eq!(first(&a.page), Some(1));
            assert_eq!(
                first(&b.page),
                if matches!(rule, Rule::Published) {
                    None
                } else {
                    Some(1)
                }
            );
            assert_eq!(distinct(&a.page, 35), 35);
            assert_eq!(distinct(&b.page, 35), 35);
            if matches!(rule, Rule::Choice) {
                assert_eq!(ids(&a.page), ids(&b.page));
            }
        }
        posts.reverse();
        up.reverse();
        checks += 1;
    }
    println!(
        "  Sacha's best rank on the 35-post page: published 1 -> absent, swap 1 -> 1, choice 1 -> 1. Forward and reverse orders."
    );
    checks
}
fn main() {
    assert_eq!(params::TOP_K_CANDIDATES_TO_SELECT, 50);
    assert_eq!(params::RESULT_SIZE, 35);
    println!(
        "Cached uses base scores. Prediction uses the numbers as percentages of predicted reader replies."
    );
    let mut core = 0;
    let mut extended = 0;
    for mode in [Input::Cached, Input::Prediction] {
        core += count_case(mode, 7.);
        core += rank_case(mode, 10., 11.);
        core += count_case(mode, 8.);
        core += rank_case(mode, 10.6, 10.7);
        core += crossover(mode);
        core += resort(mode);
        extended += crowd(mode);
        extended += gate_case(mode);
        extended += blocked(mode);
    }
    assert_eq!((core, extended), (144, 12));
    println!(
        "\nPASS: {core} comparisons over every input order of 12 small scenarios and {extended} comparisons in forward and reverse order of 6 larger scenarios."
    );
}
