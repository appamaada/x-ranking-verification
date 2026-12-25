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
// This independent replay checks specified alternatives. It is not a Rust port of
// the proved policy. All candidates pass eligibility; no other services run.
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default, Debug)]
struct Author {
    first: usize,
    best: f64,
    count: usize,
}
#[derive(Default, Debug)]
struct Stats {
    standalone: f64,
    displayed: f64,
    pool: f64,
    by_author: BTreeMap<u64, Author>,
    adjacent: usize,
    sum_sq: usize,
    max_count: usize,
}

fn number(posts: &[Post], id: u64) -> f64 {
    posts
        .iter()
        .find(|p| p.tweet_id == id)
        .unwrap()
        .score
        .unwrap()
}

fn stats(page: &[Post], standalone: &[Post]) -> Stats {
    let mut result = Stats::default();
    let mut terms = Vec::new();
    for (i, p) in page.iter().enumerate() {
        let q = number(standalone, p.tweet_id);
        let a = result
            .by_author
            .entry(p.author_id)
            .or_insert_with(|| Author {
                first: i + 1,
                ..Default::default()
            });
        a.best = a.best.max(q);
        a.count += 1;
        result.standalone += q;
        result.pool += p.score.unwrap();
        // These fixtures have at most two displayed tweets per author and
        // put the stronger standalone tweet first within each author.
        assert!(a.count <= 2 && (a.count == 1 || q < a.best));
        terms.push((p.tweet_id, q * if a.count == 1 { 1.0 } else { 0.625 }));
    }
    terms.sort_by_key(|x| x.0);
    result.displayed = terms.iter().map(|x| x.1).sum();
    result.adjacent = page
        .windows(2)
        .filter(|pair| pair[0].author_id == pair[1].author_id)
        .count();
    result.sum_sq = result.by_author.values().map(|a| a.count * a.count).sum();
    result.max_count = result.by_author.values().map(|a| a.count).max().unwrap();
    result
}

fn summary(label: &str, page: &[Post], s: &Stats) {
    println!(
        "  {label} {:?} | standalone {:.8} displayed {:.8} frozen-pool {:.8} | authors {} HHI {}/{} max {}/{} adjacent {}",
        ids(page),
        s.standalone,
        s.displayed,
        s.pool,
        s.by_author.len(),
        s.sum_sq,
        page.len().pow(2),
        s.max_count,
        page.len(),
        s.adjacent
    );
    for (id, a) in &s.by_author {
        println!("    author {id} first {} best {:.8}", a.first, a.best);
    }
}

#[derive(Clone, Copy, PartialEq, Debug)]
enum Fixture {
    StrictWinners,
    OrderOnly,
    ThreadTies,
    RankTies,
}

fn check(
    batch: &[Tweet],
    input: Input,
    x_ids: &[u64],
    proposed_ids: &[u64],
    fixture: Fixture,
    print: bool,
) {
    let six = fixture != Fixture::OrderOnly;
    let q = ScoredPostsQuery::default();
    let scored = score(batch, input, true);
    let standalone = score(batch, input, false);
    let pool = top::TopKScoreSelector.select(&q, scored).selected;
    let eligible = eligible(&q, pool);
    assert_eq!(eligible.len(), batch.len());
    let mut x = dedup::DedupConversationFilter
        .filter(&q, eligible.clone())
        .kept;
    x.truncate(params::RESULT_SIZE);
    let dropped = match fixture {
        Fixture::StrictWinners => 4,
        Fixture::OrderOnly => 0,
        Fixture::ThreadTies => 5,
        Fixture::RankTies => 7,
    };
    assert_eq!(x.len(), batch.len() - dropped);
    assert_eq!(ids(&x[..x_ids.len()]), x_ids);
    assert!(x[x_ids.len()..].iter().all(|p| p.tweet_id >= 1000));
    let mut proposal: Vec<_> = proposed_ids
        .iter()
        .map(|id| eligible.iter().find(|p| p.tweet_id == *id).unwrap().clone())
        .collect();
    proposal.extend_from_slice(&x[x_ids.len()..]);
    let threads = |page: &[Post]| page.iter().map(dedup::thread).collect::<BTreeSet<_>>();
    assert_eq!(x.len(), proposal.len());
    assert_eq!(threads(&x), threads(&proposal));
    assert_eq!(threads(&proposal).len(), proposal.len());
    let a = stats(&x, &standalone);
    let b = stats(&proposal, &standalone);
    assert_eq!((a.adjacent, b.adjacent), (1, 0));
    for (id, old) in &a.by_author {
        let new = &b.by_author[id];
        assert!(new.first <= old.first && new.best >= old.best);
        assert_eq!(new.first < old.first, six && *id == 2);
        assert_eq!(new.best > old.best, six && *id == 2);
    }
    if six {
        assert!(b.standalone > a.standalone && b.displayed > a.displayed);
        if fixture == Fixture::StrictWinners {
            assert!(b.pool < a.pool);
        } else {
            // Frozen scores exactly equal within each replaced conversation.
            assert_eq!(a.pool, b.pool);
            assert_eq!(number(&eligible, 102), number(&eligible, 303));
            assert_eq!(number(&eligible, 202), number(&eligible, 201));
        }
        // Descending standalone, resolving equal quality by increasing tweet ID.
        for pair in proposal.windows(2) {
            let (i, j) = (pair[0].tweet_id, pair[1].tweet_id);
            let (q, r) = (number(&standalone, i), number(&standalone, j));
            assert!(q > r || (q == r && i < j));
        }
        // Full standalone relevance also increases at ranks 2 and 3,
        // stays equal elsewhere, and never decreases at any rank.
        for (i, (old, new)) in x.iter().zip(&proposal).enumerate() {
            let before = number(&standalone, old.tweet_id);
            let after = number(&standalone, new.tweet_id);
            assert!(after >= before);
            assert_eq!(after > before, i == 1 || i == 2);
        }
        assert_eq!(b.by_author.len(), a.by_author.len() + 1);
        assert_eq!(a.sum_sq, b.sum_sq + 2);
        assert_eq!((a.max_count, b.max_count), (2, 1));
        assert_eq!((a.by_author[&2].first, b.by_author[&2].first), (3, 2));
        if matches!(input, Input::Cached) && x.len() == 3 {
            let (expected, best) = match fixture {
                Fixture::StrictWinners => ((232.5, 253., 206.25, 180.9375, 177.0625), (67.5, 89.)),
                Fixture::ThreadTies => ((230., 248., 204.125, 167., 167.), (66., 84.)),
                Fixture::RankTies => {
                    // This stronger example preserves even the X score at each rank.
                    for (left, right) in x.iter().zip(&proposal) {
                        assert_eq!(left.score, right.score);
                    }
                    assert_eq!(number(&eligible, 102), 18.046875);
                    assert_eq!(number(&eligible, 202), 18.046875);
                    (
                        (165.125, 200., 154.296875, 131.09375, 131.09375),
                        (41.25, 52.5),
                    )
                }
                Fixture::OrderOnly => unreachable!(),
            };
            assert_eq!(
                (a.standalone, b.standalone, a.displayed, a.pool, b.pool),
                expected
            );
            assert_eq!(b.displayed, b.standalone);
            assert_eq!((a.by_author[&2].best, b.by_author[&2].best), best);
        }
    } else {
        assert_eq!(
            ids(&x).into_iter().collect::<BTreeSet<_>>(),
            ids(&proposal).into_iter().collect::<BTreeSet<_>>()
        );
        assert_eq!(a.displayed, b.displayed);
        assert!((a.standalone - b.standalone).abs() < 1e-10 && (a.pool - b.pool).abs() < 1e-10);
        assert_eq!(a.by_author.len(), b.by_author.len());
        assert_eq!(a.sum_sq, b.sum_sq);
        assert_eq!(a.max_count, b.max_count);
    }
    if print {
        println!("{fixture:?} {input:?} | eligible IDs and their frozen X scores");
        for p in &eligible {
            println!("  {} {:.8}", p.tweet_id, p.score.unwrap());
        }
        summary("X", &x, &a);
        summary("proposal", &proposal, &b);
    }
}

fn main() {
    assert_eq!(params::RESULT_SIZE, 35);
    assert_eq!(params::TOP_K_CANDIDATES_TO_SELECT, 50);
    let mut checks = 0;
    for input in [Input::Cached, Input::Prediction] {
        let mut focal = [
            tweet(1, 101, None, 95.),
            tweet(1, 102, None, 70.),
            tweet(2, 201, None, 89.),
            tweet(2, 202, Some(201), 90.),
            tweet(2, 203, Some(101), 94.),
            tweet(3, 301, Some(101), 96.),
            tweet(3, 303, Some(102), 92.),
        ];
        for extra in [0, 32] {
            let mut n = 0;
            permute(&mut focal, 0, &mut |ps| {
                let mut batch = ps.to_vec();
                for j in 0..extra {
                    batch.push(tweet(1000 + j, 1000 + j, None, 1. + (j as f64) / 10.));
                }
                check(
                    &batch,
                    input,
                    &[101, 102, 202],
                    &[101, 201, 303],
                    Fixture::StrictWinners,
                    n == 0 && extra == 0,
                );
                n += 1;
            });
            assert_eq!(n, 5040);
            checks += n;
        }
        let mut ordered = [
            tweet(1, 101, None, 96.),
            tweet(1, 102, None, 64.),
            tweet(2, 201, None, 88.),
            tweet(2, 202, None, 72.),
        ];
        let mut n = 0;
        permute(&mut ordered, 0, &mut |ps| {
            check(
                ps,
                input,
                &[101, 201, 202, 102],
                &[101, 201, 102, 202],
                Fixture::OrderOnly,
                n == 0,
            );
            n += 1;
        });
        assert_eq!(n, 24);
        checks += n;
    }
    assert_eq!(checks, 20208);
    println!(
        "Passed 20,160 six-dimension replays (7! focal permutations × 2 score paths × 2 sizes) and 48 order-only replays (4! × 2)."
    );

    let mut thread_ties = [
        tweet(1, 101, None, 95.),
        tweet(1, 102, None, 69.),
        tweet(2, 202, Some(201), 88.),
        tweet(2, 201, None, 84.),
        tweet(3, 303, Some(102), 92.),
        tweet(2, 203, Some(101), 94.),
        tweet(2, 204, Some(101), 90.),
        tweet(3, 301, Some(101), 96.),
    ];
    let mut rank_ties = [
        tweet(1, 101, None, 95.),
        tweet(1, 102, None, 28.875),
        tweet(2, 202, Some(201), 55.),
        tweet(2, 201, None, 52.5),
        tweet(3, 303, Some(102), 70.),
        tweet(2, 203, Some(101), 94.),
        tweet(2, 204, Some(101), 90.),
        tweet(3, 301, Some(101), 96.),
        tweet(3, 302, Some(101), 92.),
        tweet(3, 304, Some(101), 88.),
    ];
    for (fixture, tweets, expected) in [
        (Fixture::ThreadTies, &mut thread_ties[..], 10080),
        (Fixture::RankTies, &mut rank_ties[..], 453600),
    ] {
        let mut n = 0;
        let mut all = 0;
        permute(tweets, 0, &mut |ps| {
            all += 1;
            // Keep exactly the orders for which stable ties give the stated
            // winners, and in the four-way tie put 102 ahead of 202.
            let index = |id| ps.iter().position(|p| p.id == id).unwrap();
            if index(102) > index(303)
                || index(202) > index(201)
                || (fixture == Fixture::RankTies && index(102) > index(202))
            {
                return;
            }
            check(
                ps,
                Input::Cached,
                &[101, 102, 202],
                &[101, 201, 303],
                fixture,
                n == 0,
            );
            n += 1;
        });
        assert_eq!(all, (1..=tweets.len()).product::<usize>());
        assert_eq!(n, expected);
        checks += n;
        println!(
            "{fixture:?} | verified {n} stable-compatible input orders out of {all} permutations."
        );
    }
    assert_eq!(checks, 483888);
    println!("Passed {checks} replay checks in total.");
}
