//! rustc --edition 2024 -O --test checks.rs -o /tmp/thread-checks
//! /tmp/thread-checks --test-threads=1 --nocapture
mod choice;
use choice::{Tweet, select};
use std::cmp::Ordering;
use std::time::Instant;

fn tweet(id: u64, author: u64, thread: u64, score: f64) -> Tweet {
    Tweet {
        id,
        author,
        thread,
        score,
    }
}

fn ids(xs: &[Tweet]) -> Vec<u64> {
    xs.iter().map(|x| x.id).collect()
}

#[test]
fn previous_counterexamples() {
    // Authors 1, 2 and 3 stand for Sacha, Ada and Bob. All numbers already
    // include the 0.75 reply multiplier. Two authors require declining 8.
    let items = [
        tweet(0, 1, 50, 9.0 * 0.75),
        tweet(1, 1, 100, 8.0),
        tweet(2, 2, 100, 7.0 * 0.75),
    ];
    let got = select(&items, 2);
    assert_eq!(ids(&got), [0, 2]);
    assert_eq!(ids(&select(&items, 1)), [1]);
    println!(
        "author count at k=2: Sacha {:.2}, Ada {:.2}",
        got[0].score, got[1].score
    );

    for reply in [10.0, 11.0] {
        let got = select(
            &[
                tweet(0, 1, 200, reply * 0.75),
                tweet(1, 1, 100, 8.0),
                tweet(2, 2, 200, 9.0),
                tweet(3, 3, 300, 7.0),
            ],
            3,
        );
        assert_eq!(ids(&got), [2, 1, 3]);
        println!(
            "reply at {reply}: Ada {}, Sacha {}, Bob {}",
            got[0].score, got[1].score, got[2].score
        );
    }
}

#[test]
fn edges_and_visibility() {
    assert!(select(&[], usize::MAX).is_empty());
    let xs = [
        tweet(9, 1, 1, 100.0),
        tweet(4, 1, 2, 0.0),
        tweet(3, 2, 1, -0.0),
        tweet(2, 2, 1, 0.0),
        tweet(7, 1, 3, 0.0),
    ];
    assert!(select(&xs, 0).is_empty());
    // The highest score cannot be in a maximum-coverage pair.
    assert_eq!(ids(&select(&xs, usize::MAX)), [2, 4, 7]);
    // Removing the other author before selection frees the strongest tweet.
    let allowed: Vec<_> = xs.iter().copied().filter(|x| x.author != 2).collect();
    assert_eq!(ids(&select(&allowed, usize::MAX)), [9, 4, 7]);
    let none: Vec<_> = xs.iter().copied().filter(|_| false).collect();
    assert!(select(&none, 100).is_empty());
    // A repeat may have more points than someone else's first appearance.
    let xs = [
        tweet(0, 1, 1, 10.0),
        tweet(1, 1, 2, 9.0),
        tweet(2, 2, 3, 1.0),
    ];
    assert_eq!(ids(&select(&xs, 3)), [0, 2, 1]);
}

#[test]
#[should_panic(expected = "duplicate tweet ID")]
fn duplicate_id_rejected() {
    select(&[tweet(4, 1, 2, 1.0), tweet(4, 2, 3, 2.0)], 1);
}

#[test]
#[should_panic(expected = "invalid standalone score")]
fn nonfinite_rejected() {
    select(&[tweet(0, 1, 2, f64::NAN)], 1);
}

#[test]
#[should_panic(expected = "invalid standalone score")]
fn negative_rejected() {
    select(&[tweet(0, 1, 2, -1.0)], 1);
}

// Independent oracle. Enumerate *every ordered feed*, with no matching,
// augmenting paths or feasibility pruning. Each shorter valid feed extends
// to one of these by choosing one tweet for each unrepresented thread.
#[derive(Debug)]
struct Feed {
    order: Vec<usize>,
    diversity: Vec<usize>,
}

fn feeds(xs: &[Tweet], prefix: &mut Vec<usize>, output: &mut Vec<Feed>) {
    let mut extended = false;
    for (i, t) in xs.iter().enumerate() {
        if prefix.iter().all(|&j| xs[j].thread != t.thread) {
            extended = true;
            prefix.push(i);
            feeds(xs, prefix, output);
            prefix.pop();
        }
    }
    if !extended {
        let mut count = 0;
        let mut diversity = Vec::new();
        for (pos, &i) in prefix.iter().enumerate() {
            if prefix[..pos].iter().all(|&j| xs[j].author != xs[i].author) {
                count += 1;
            }
            diversity.push(count);
        }
        output.push(Feed {
            order: prefix.clone(),
            diversity,
        });
    }
}

fn quality(a: &Feed, b: &Feed, xs: &[Tweet], k: usize) -> Ordering {
    // Maximize the entire vector of distinct author counts first. Then
    // maximize tweet priority from the first position to the last.
    a.diversity[..k].cmp(&b.diversity[..k]).then_with(|| {
        for i in 0..k {
            let x = xs[a.order[i]];
            let y = xs[b.order[i]];
            if x.score != y.score {
                return if x.score > y.score {
                    Ordering::Greater
                } else {
                    Ordering::Less
                };
            }
            if x.id != y.id {
                return y.id.cmp(&x.id);
            }
        }
        Ordering::Equal
    })
}

fn check_feed(xs: &[Tweet], options: &[Feed], limit: usize) -> Vec<Tweet> {
    let k = limit.min(options[0].order.len());
    let optimal = options.iter().max_by(|a, b| quality(a, b, xs, k)).unwrap();
    let result = select(xs, limit);
    assert_eq!(result.len(), k);
    assert!(
        result
            .iter()
            .zip(&optimal.order)
            .all(|(t, &i)| t.id == xs[i].id),
        "wrong optimum for {xs:?}, limit {limit}: {result:?}, expected {optimal:?}"
    );
    // Verify per-prefix domination separately from lexicographic optimality.
    for rival in options {
        for i in 0..k {
            assert!(optimal.diversity[i] >= rival.diversity[i]);
        }
    }
    for (i, t) in result.iter().enumerate() {
        assert!(result[..i].iter().all(|x| x.thread != t.thread));
        let lead = result.iter().find(|x| x.author == t.author).unwrap();
        assert!(lead.score >= t.score);
    }
    let mut reversed = xs.to_vec();
    reversed.reverse();
    let other = select(&reversed, limit);
    assert!(result.iter().zip(other).all(|(x, y)| x.id == y.id));
    result
}

// Restricted-growth strings enumerate all set partitions up to renaming.
// Input indices are the unique fixed priority keys in this enumeration.
fn partitions(n: usize) -> Vec<Vec<u64>> {
    let mut parts = vec![vec![0]];
    for _ in 1..n {
        let mut next = Vec::new();
        for p in &parts {
            for j in 0..=p.iter().max().unwrap() + 1 {
                let mut q = p.clone();
                q.push(j);
                next.push(q);
            }
        }
        parts = next;
    }
    parts
}

fn own_gain(xs: &[Tweet], ys: &[Tweet]) -> Option<u64> {
    let mut improving = None;
    for (x, y) in xs.iter().zip(ys) {
        if x.score > y.score {
            return None;
        }
        if x.score < y.score {
            if improving.is_some_and(|author| author != x.author) {
                return None;
            }
            improving = Some(x.author);
        }
    }
    improving
}

fn grid(n: usize, levels: usize) {
    let parts = partitions(n);
    let mut cases = 0u64;
    let mut transitions = 0u64;
    let mut visible = 0u64;
    let mut multi = 0u64;
    for a in &parts {
        for c in &parts {
            let profiles: Vec<Vec<_>> = (0..levels.pow(n as u32))
                .map(|mut mask| {
                    (0..n)
                        .map(|i| {
                            let score = mask % levels;
                            mask /= levels;
                            tweet(i as u64, a[i], c[i], score as f64)
                        })
                        .collect()
                })
                .collect();
            let mut options = Vec::new();
            feeds(&profiles[0], &mut Vec::new(), &mut options);
            let mut gains = Vec::new();
            for (i, xs) in profiles.iter().enumerate() {
                for (j, ys) in profiles.iter().enumerate() {
                    if let Some(author) = own_gain(xs, ys) {
                        let many = xs.iter().zip(ys).filter(|(x, y)| x.score < y.score).count() > 1;
                        gains.push((i, j, author, many));
                    }
                }
            }
            for limit in 1..=n {
                let outcomes: Vec<_> = profiles
                    .iter()
                    .map(|xs| check_feed(xs, &options, limit))
                    .collect();
                cases += outcomes.len() as u64;
                for &(i, j, author, many) in &gains {
                    transitions += 1;
                    multi += u64::from(many);
                    // An absent author has infinite rank and cannot drop.
                    if let Some((r, t)) = outcomes[i]
                        .iter()
                        .enumerate()
                        .find(|(_, x)| x.author == author)
                    {
                        visible += 1;
                        let (s, u) = outcomes[j]
                            .iter()
                            .enumerate()
                            .find(|(_, x)| x.author == author)
                            .expect("an improvement dropped a represented author");
                        assert!(
                            s <= r && t.score <= u.score,
                            "author {author} lost at limit {limit}: {:?} -> {:?}; {:?} -> {:?}",
                            profiles[i],
                            profiles[j],
                            outcomes[i],
                            outcomes[j]
                        );
                    }
                }
            }
        }
    }
    println!(
        "{n} posts, {levels} score levels, {} partitions per axis: {cases} feed/cap cases, {transitions} own-score changes ({visible} initially present; {multi} multi-post changes)",
        parts.len()
    );
}

#[test]
fn exhaustive() {
    grid(4, 3);
    grid(5, 2);
}

#[test]
fn sample_cost() {
    // Illustrative timings for a fixed synthetic shape, not service latency.
    for n in [50_u64, 500, 5000] {
        let edges: Vec<_> = (0..n)
            .map(|i| {
                tweet(
                    i,
                    (i * 17 + i / 13) % (n / 3),
                    (i * 29 + i / 11) % (n / 2),
                    ((i * 97) % 109) as f64,
                )
            })
            .collect();
        let limit = 35;
        let _ = select(&edges, limit);
        let mut times = Vec::new();
        for _ in 0..31 {
            let start = Instant::now();
            let result = select(std::hint::black_box(&edges), limit);
            std::hint::black_box(result);
            times.push(start.elapsed());
        }
        times.sort();
        println!(
            "synthetic n={n}, cap={limit}, 31 repeats, median {:?}, second-slowest {:?}",
            times[15], times[29]
        );
    }
}
