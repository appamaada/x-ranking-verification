// The README's three-tweet example, followed past scoring.
// paradox.sh puts the modules and stand-ins from replay.rs above this file.

const YOUR_ORIGINAL: u64 = 100;
const ADAS_ORIGINAL: u64 = 200;
const YOUR_OTHER: u64 = 300;
const SOMEONE_ELSES: u64 = 50;

#[derive(Clone, Copy)]
struct Tweet {
    id: u64,
    author: u64,
    start: f64,
    reply_to: Option<u64>,
    repost_of: Option<u64>,
}

/// X's published defaults for the main For You feed.
fn weights() -> weights::ValueModelWeights {
    weights::ValueModelWeights {
        enable_author_diversity: true,
        author_diversity_decay: 0.5,
        author_diversity_floor: 0.25,
        oon_rescore_in_network_replies_retweets: true,
        ..Default::default()
    }
}

/// Score, sort and filter with X's code. Every tweet passes the visibility checks.
fn feed(tweets: &[Tweet], swap: bool) -> Vec<Post> {
    let inputs: Vec<_> = tweets
        .iter()
        .map(|t| CandidateScoringInputs {
            author_id: t.author,
            in_network: Some(true),
            is_reply: t.reply_to.is_some(),
            is_retweet: t.repost_of.is_some(),
            weighted_score: Some(t.start),
            ..Default::default()
        })
        .collect();
    let context = QueryScoringContext {
        effective_oon_weight: 0.75,
        ..Default::default()
    };
    let scores = if swap {
        let enabled = weights::ValueModelWeights {
            author_diversity_exempt_best_post: true,
            ..weights()
        };
        proposed::compute_value_scores(&enabled, &context, &inputs).scores
    } else {
        published::compute_value_scores(&weights(), &context, &inputs).scores
    };
    let posts = tweets
        .iter()
        .zip(scores)
        .map(|(t, score)| Post {
            tweet_id: t.id,
            author_id: t.author,
            score: Some(score),
            ancestors: t.reply_to.into_iter().collect(),
            retweeted_tweet_id: t.repost_of,
            visibility_action: Some(models::Action::Allow),
            drop_ancillary_posts: Some(false),
            ancestor_has_video: Some(false),
            ..Default::default()
        })
        .collect();
    let query = ScoredPostsQuery::default();
    let mut posts = top::TopKScoreSelector.select(&query, posts).selected;
    let filters: [&dyn Filter<ScoredPostsQuery, Post>; 4] = [
        &vf::VFFilter,
        &ancillary::AncillaryVFFilter,
        &video::AncestorVideoFilter,
        &dedup::DedupConversationFilter,
    ];
    for filter in filters {
        if filter.enable(&query) {
            posts = filter.filter(&query, posts).kept;
        }
    }
    posts
}

fn place(feed: &[Post]) -> Option<usize> {
    feed.iter()
        .position(|p| p.tweet_id == YOUR_ORIGINAL)
        .map(|i| i + 1)
}

fn show(feed: &[Post], other: &str) -> String {
    let name = |id| match id {
        YOUR_ORIGINAL => "your original",
        ADAS_ORIGINAL => "Ada",
        _ => other,
    };
    feed.iter()
        .map(|p| format!("{} {}", name(p.tweet_id), p.score.unwrap()))
        .collect::<Vec<_>>()
        .join(", ")
}

fn main() {
    let cases = [
        (
            "Reply in another thread",
            "reply",
            Some(SOMEONE_ELSES),
            None,
            Some(3),
        ),
        ("Repost", "repost", None, Some(SOMEONE_ELSES), Some(3)),
        (
            "Reply under your original",
            "reply",
            Some(YOUR_ORIGINAL),
            None,
            None,
        ),
    ];
    println!(
        "Your original starts at 8 and Ada's at 7. The feed after X's scoring, sorting and filters."
    );
    for (label, other, reply_to, repost_of, after) in cases {
        let tweets = |start| {
            let tweet = |id, author, start| Tweet {
                id,
                author,
                start,
                reply_to: None,
                repost_of: None,
            };
            [
                Tweet {
                    reply_to,
                    repost_of,
                    ..tweet(YOUR_OTHER, 1, start)
                },
                tweet(YOUR_ORIGINAL, 1, 8.0),
                tweet(ADAS_ORIGINAL, 2, 7.0),
            ]
        };
        println!("{label}");
        for (start, expected) in [(7.875, Some(1)), (8.0, after)] {
            let (x, ours) = (feed(&tweets(start), false), feed(&tweets(start), true));
            assert_eq!((place(&x), place(&ours)), (expected, Some(1)));
            println!("  Starts at {start}");
            println!("    X    {}", show(&x, other));
            println!("    Fix  {}", show(&ours, other));
        }
        // Just above the tie, the input order no longer matters.
        for order in [
            [0, 1, 2],
            [0, 2, 1],
            [1, 0, 2],
            [1, 2, 0],
            [2, 0, 1],
            [2, 1, 0],
        ] {
            let shuffled = order.map(|i| tweets(8.125)[i]);
            assert_eq!(place(&feed(&shuffled, false)), after);
            assert_eq!(place(&feed(&shuffled, true)), Some(1));
        }
    }
    println!("At 8.125 the outcomes are the same in all 6 input orders.");

    // This tie previously cost one author in the top two, or in the top
    // fifty when 48 unrelated originals came first.
    let mut tweets = vec![
        Tweet {
            id: YOUR_OTHER,
            author: 1,
            start: 1.2,
            reply_to: Some(SOMEONE_ELSES),
            repost_of: None,
        },
        Tweet {
            id: ADAS_ORIGINAL,
            author: 2,
            start: 0.5625,
            reply_to: None,
            repost_of: None,
        },
        Tweet {
            id: YOUR_ORIGINAL,
            author: 1,
            start: 0.9,
            reply_to: None,
            repost_of: None,
        },
    ];
    for pad in [0usize, 48] {
        for i in 0..pad {
            let id = i as u64 + 1000;
            tweets.push(Tweet {
                id,
                author: id,
                start: 2.0,
                reply_to: None,
                repost_of: None,
            });
        }
        let k = pad + 2;
        for enabled in [false, true] {
            let result = feed(&tweets, enabled);
            let count = result
                .iter()
                .take(k)
                .map(|p| p.author_id)
                .collect::<std::collections::BTreeSet<_>>()
                .len();
            assert_eq!(result.len(), tweets.len().min(50));
            assert_eq!(count, k);
            println!("Rounded tie, switch {enabled}, top {k}: {count} authors.");
        }
    }
}
