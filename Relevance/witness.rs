//! Replay examples against the actual selector. All scores and sums here are
//! integers below 2^53, exactly representable in f64. Ratios are for display.
mod choice;
use choice::{select, Tweet};
use std::collections::BTreeSet;

fn sum(page: &[Tweet]) -> u64 {
    page.iter()
        .map(|t| {
            assert_eq!(t.score as u64 as f64, t.score);
            t.score as u64
        })
        .sum()
}

fn visible(page: &[Tweet], author: u64) -> (usize, u64) {
    let i = page.iter().position(|t| t.author == author).unwrap();
    (i + 1, page[i].score as u64)
}

fn check_page(page: &[Tweet], k: usize) {
    assert_eq!(page.len(), k);
    assert_eq!(
        page.iter().map(|t| t.author).collect::<BTreeSet<_>>().len(),
        k
    );
    assert_eq!(
        page.iter().map(|t| t.thread).collect::<BTreeSet<_>>().len(),
        k
    );
    assert!(page
        .windows(2)
        .all(|w| w[0].score > w[1].score || (w[0].score == w[1].score && w[0].id < w[1].id)));
}

fn two_by_two() {
    // IDs in order: Sacha X, Sacha Y, Ada X, Ada Y.
    for (reply, best, expected) in [(1, 12, (1, 10)), (4, 13, (2, 4))] {
        let tweets: Vec<_> = [10, reply, 9, 2]
            .iter()
            .enumerate()
            .map(|(i, &score)| Tweet {
                id: i as u64,
                author: (i / 2) as u64,
                thread: (i % 2) as u64,
                score: score as f64,
            })
            .collect();
        let same = [tweets[0], tweets[3]];
        let shifted = [tweets[2], tweets[1]];
        let optimal = if sum(&same) > sum(&shifted) {
            same
        } else {
            shifted
        };
        let chosen = select(&tweets, 2);
        check_page(&optimal, 2);
        check_page(&chosen, 2);
        assert_eq!(sum(&optimal), best);
        assert_eq!(visible(&optimal, 0), expected);
        assert_eq!(sum(&chosen), 12);
        assert_eq!(visible(&chosen, 0), (1, 10));
        println!("Sacha Y = {reply}   best sum {best}, Sacha (rank, score) {expected:?}   Thread Choice 12, Sacha (1, 10)");
    }
}

// Every perfect matching on this cycle is either all same-thread or all
// shifted. A shifted choice blocks the next author's same-thread choice,
// propagating around the cycle.
fn side(tweets: &[Tweet], shifted: bool) -> Vec<Tweet> {
    let mut result: Vec<_> = tweets
        .iter()
        .copied()
        .filter(|t| (t.author != t.thread) == shifted)
        .collect();
    result.sort_by_key(|t| (std::cmp::Reverse(t.score as u64), t.id));
    check_page(&result, tweets.len() / 2);
    result
}

fn replay(k: u64, winner_shifted: bool) {
    const H: u64 = 1_000_000_000;
    let mut tweets = Vec::new();
    for shifted in [false, true] {
        for author in 0..k {
            let score = if author == if shifted { k - 1 } else { 0 } {
                H
            } else if author == 0 || author == k - 1 {
                0
            } else {
                k - 1 - author
            };
            tweets.push(Tweet {
                // Both H tweets tie. Assign lower IDs to one whole side
                // for this run and never touch them during the raises.
                id: if shifted == winner_shifted {
                    author
                } else {
                    k + author
                },
                author,
                thread: (author + shifted as u64) % k,
                score: score as f64,
            });
        }
    }
    let winner = side(&tweets, winner_shifted);
    let mut chosen = select(&tweets, k as usize);
    check_page(&chosen, k as usize);
    let ids = |page: &[Tweet]| page.iter().map(|t| t.id).collect::<Vec<_>>();
    assert_eq!(ids(&chosen), ids(&winner));
    assert_eq!(sum(&winner), sum(&side(&tweets, !winner_shifted)));
    let first = if winner_shifted { k - 1 } else { 0 };
    for (step, author) in std::iter::once(first).chain(1..k - 1).enumerate() {
        let previous = visible(&chosen, author);
        assert_eq!(previous.0, step + 1);
        let change = tweets.iter_mut().find(|t| t.id == k + author).unwrap();
        let raised = H - 1 - step as u64;
        assert!(change.score < raised as f64);
        change.score = raised as f64;

        // Switching would drop the improving author's rank by one.
        let alternate = side(&tweets, !winner_shifted);
        assert_eq!(visible(&alternate, author), (step + 2, raised));
        chosen = select(&tweets, k as usize);
        check_page(&chosen, k as usize);
        assert_eq!(visible(&chosen, author), previous);
        assert_eq!(ids(&chosen), ids(&winner));
    }

    let total = sum(&chosen);
    let best = sum(&side(&tweets, !winner_shifted));
    assert_eq!(total, H + (k - 1) * (k - 2) / 2);
    assert_eq!(best, k * H - k * (k - 1) / 2);
    // Exact cross-products check 1/k <= total/best < 1/k + 0.0000001.
    assert!(k * total >= best);
    assert!((k * total - best) * 10_000_000 < k * best);
    let name = if winner_shifted { "shift" } else { "same " };
    println!(
        "k={k:3}   {name}   {total}/{best} = {:.10}   1/k = {:.10}",
        total as f64 / best as f64,
        1.0 / k as f64
    );
}

fn main() {
    two_by_two();
    for k in [2, 3, 5, 10, 35, 100] {
        replay(k, false);
        replay(k, true);
    }
}
