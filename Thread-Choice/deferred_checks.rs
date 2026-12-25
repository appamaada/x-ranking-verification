//! rustc --edition 2024 -O --test deferred_checks.rs -o /tmp/deferred-checks
//! /tmp/deferred-checks --test-threads=1 --nocapture
mod choice;
mod deferred;
use choice::{Tweet, select};
use deferred::{
    Cost, Failure, Page,
    Verdict::{Allow, Deny, Unknown},
    select_deferred, select_two_batches,
};
use std::collections::BTreeSet;

fn tweet(id: u64, author: u64, thread: u64, score: f64) -> Tweet {
    Tweet {
        id,
        author,
        thread,
        score,
    }
}
fn ids(ts: &[Tweet]) -> Vec<u64> {
    ts.iter().map(|t| t.id).collect()
}

fn compare(ts: &[Tweet], limit: usize, allow: impl Fn(u64) -> bool) -> Page {
    let page = compare_mode(ts, limit, &allow, false);
    let bounded = compare_mode(ts, limit, &allow, true);
    assert_eq!(ids(&page.tweets), ids(&bounded.tweets));
    assert!(page.cost.checked <= bounded.cost.checked);
    assert!(bounded.cost.batches <= page.cost.batches);
    page
}
fn compare_mode(ts: &[Tweet], limit: usize, allow: impl Fn(u64) -> bool, bounded: bool) -> Page {
    let eligible: Vec<_> = ts.iter().copied().filter(|t| allow(t.id)).collect();
    let expected = select(&eligible, limit);
    let mut checked = BTreeSet::new();
    let mut batches = 0;
    let checker = |request: &[u64]| {
        batches += 1;
        assert!(!request.is_empty());
        if bounded && batches > 1 {
            assert_eq!(batches, 2);
            assert_eq!(request.len() + checked.len(), ts.len());
        } else {
            assert!(request.len() <= limit);
        }
        assert!(request.windows(2).all(|pair| pair[0] < pair[1]));
        // Deliberately return answers in reverse order.
        Ok::<_, ()>(
            request
                .iter()
                .rev()
                .map(|&id| {
                    assert!(checked.insert(id), "duplicate lookup of {id}");
                    (id, if allow(id) { Allow } else { Deny })
                })
                .collect(),
        )
    };
    let page = if bounded {
        select_two_batches(ts, limit, checker)
    } else {
        select_deferred(ts, limit, checker)
    }
    .unwrap();
    if bounded {
        assert!(page.cost.selections <= 3);
    }
    assert_eq!(
        ids(&page.tweets),
        ids(&expected),
        "limit {limit}, input {ts:?}"
    );
    assert!(
        page.tweets
            .iter()
            .all(|t| checked.contains(&t.id) && allow(t.id))
    );
    assert_eq!(page.cost.checked, checked.len());
    assert_eq!(
        page.cost.denied,
        checked.iter().filter(|&&id| !allow(id)).count()
    );
    assert_eq!(page.cost.batches, batches);
    assert!(page.cost.checked <= ts.len());
    assert!(page.cost.selections <= page.cost.denied + 1);
    page
}
fn partitions(n: usize) -> Vec<Vec<u64>> {
    let mut all = vec![vec![0]];
    for _ in 1..n {
        let mut next = Vec::new();
        for p in all {
            for i in 0..=p.iter().max().unwrap() + 1 {
                let mut v = p.clone();
                v.push(i);
                next.push(v);
            }
        }
        all = next;
    }
    all
}
#[test]
fn every_four_tweet_snapshot() {
    let parts = partitions(4);
    let mut cases = 0;
    for authors in &parts {
        for threads in &parts {
            for scores in 0..81 {
                let ts: Vec<_> = (0..4)
                    .rev()
                    .map(|i| {
                        tweet(
                            i as u64,
                            authors[i],
                            threads[i],
                            ((scores / 3usize.pow(i as u32)) % 3) as f64,
                        )
                    })
                    .collect();
                for mask in 0u64..16 {
                    for k in 0..=4 {
                        compare(&ts, k, |id| mask & (1 << id) != 0);
                        cases += 1;
                    }
                }
            }
        }
    }
    assert_eq!(cases, 1_458_000);
    println!(
        "{cases} snapshots per policy (2,916,000 ordered page comparisons to full validation) across all four-tweet author/thread partitions, three score levels, all eligibility subsets and caps 0 to 4."
    );
}
#[test]
fn a_denial_can_demote_an_approved_tweet() {
    // The highest-scoring first tweet cannot share a two-author matching
    // with either alternative. Once the second author is denied, it can win.
    let ts = [
        tweet(0, 1, 1, 8.),
        tweet(1, 1, 2, 6.75),
        tweet(2, 2, 1, 5.25),
    ];
    assert_eq!(ids(&select(&ts, 1)), [0]);
    assert_eq!(ids(&select(&ts, 2)), [1, 2]);
    let page = compare(&ts, 1, |id| id != 0);
    assert_eq!(ids(&page.tweets), [1]);
    let page = compare(&ts, 2, |id| id != 2);
    assert_eq!(ids(&page.tweets), [0, 1]);
    assert_eq!(page.cost.checked, 3);
    assert_eq!(page.cost.batches, 2);
}
#[test]
fn unknown_or_inconsistent_results_abort_the_whole_page() {
    let ts = [tweet(0, 1, 1, 9.), tweet(1, 2, 2, 8.), tweet(2, 3, 3, 7.)];
    let test = |answers: Vec<(u64, deferred::Verdict)>| {
        let a = select_deferred(&ts, 2, |_| Ok::<_, ()>(answers.clone())).unwrap_err();
        let b = select_two_batches(&ts, 2, |_| Ok::<_, ()>(answers.clone())).unwrap_err();
        assert_eq!(a, b);
        a
    };
    assert_eq!(test(vec![(0, Allow), (1, Unknown)]), Failure::Unresolved(1));
    assert_eq!(test(vec![(0, Allow)]), Failure::MissingAnswer(1));
    assert_eq!(
        test(vec![(0, Allow), (0, Allow)]),
        Failure::DuplicateAnswer(0)
    );
    assert_eq!(test(vec![(0, Allow), (2, Allow)]), Failure::UnexpectedId(2));
    let err = select_deferred(&ts, 2, |ids| match ids {
        [0, 1] => Ok(vec![(0, Allow), (1, Deny)]),
        [2] => Err("timeout"),
        _ => panic!("wrong batch"),
    })
    .unwrap_err();
    assert_eq!(err, Failure::Transport("timeout"));
    assert_eq!(
        select_deferred(&[ts[0], ts[0]], 2, |_| Err(())).unwrap_err(),
        Failure::DuplicateId(0)
    );
    assert_eq!(
        select_deferred(&[tweet(3, 3, 3, f64::NAN)], 2, |_| Err(())).unwrap_err(),
        Failure::InvalidScore(3)
    );
}
fn report(label: &str, n: usize, page: &Page, expected: Cost) {
    assert_eq!(page.cost, expected);
    println!(
        "{label} | checked={}/{n}, batches={}, denied={}, selections={}, returned={}",
        page.cost.checked,
        page.cost.batches,
        page.cost.denied,
        page.cost.selections,
        page.tweets.len()
    );
}
#[test]
fn representative_costs() {
    let ts: Vec<_> = (0..70)
        .map(|id| tweet(id, id, id, (80 - id) as f64))
        .collect();
    let page = compare(&ts, 35, |_| true);
    report(
        "All pass",
        70,
        &page,
        Cost {
            checked: 35,
            batches: 1,
            denied: 0,
            selections: 1,
        },
    );
    let page = compare(&ts, 35, |id| id >= 20);
    assert_eq!(ids(&page.tweets), (20..55).collect::<Vec<_>>());
    report(
        "First 20 denied",
        70,
        &page,
        Cost {
            checked: 55,
            batches: 2,
            denied: 20,
            selections: 2,
        },
    );
    let page = compare(&ts, 35, |id| id < 34 || id == 69);
    report(
        "34 approvals followed by 35 denials and one approval",
        70,
        &page,
        Cost {
            checked: 70,
            batches: 36,
            denied: 35,
            selections: 36,
        },
    );
    let page = compare(&ts, 1, |id| id == 69);
    report(
        "One place, only last passes",
        70,
        &page,
        Cost {
            checked: 70,
            batches: 70,
            denied: 69,
            selections: 70,
        },
    );
    let page = compare(&ts, 35, |_| false);
    report(
        "None pass",
        70,
        &page,
        Cost {
            checked: 70,
            batches: 2,
            denied: 70,
            selections: 3,
        },
    );
    assert_eq!(compare(&ts, 0, |_| true).cost.checked, 0);
    assert_eq!(compare(&[], 5, |_| true).cost.checked, 0);
    // The 51-tweet cutoff witness. Most replies share Ada's thread.
    for own in [7.5, 8.25] {
        let mut pool = vec![
            tweet(0, 2, 200, 9.),
            tweet(1, 1, 100, 8.),
            tweet(2, 1, 200, own),
        ];
        pool.extend((0..48).map(|i| tweet(i + 3, i + 3, 200, (11.5 + 0.01 * i as f64) * 0.75)));
        let page = compare(&pool, 35, |_| true);
        assert_eq!(ids(&page.tweets), [0, 1]);
        report(
            &format!("51 tweets, two threads, own reply {own}"),
            51,
            &page,
            Cost {
                checked: 2,
                batches: 1,
                denied: 0,
                selections: 1,
            },
        );
    }
}

#[test]
fn second_batch_fails_closed_even_for_an_extra_id() {
    let ts = [
        tweet(0, 1, 1, 9.),
        tweet(1, 2, 2, 8.),
        tweet(2, 3, 3, 7.),
        tweet(3, 4, 4, 6.),
    ];
    // #3 would not be needed when #2 passes. If we ask about it, its
    // answer must still be valid before anything can be released.
    let test = |second: Result<Vec<(u64, deferred::Verdict)>, &'static str>| {
        select_two_batches(&ts, 2, |ids| match ids {
            [0, 1] => Ok(vec![(0, Allow), (1, Deny)]),
            [2, 3] => second.clone(),
            _ => panic!("wrong batch"),
        })
        .unwrap_err()
    };
    assert_eq!(test(Err("timeout")), Failure::Transport("timeout"));
    assert_eq!(test(Ok(vec![(2, Allow)])), Failure::MissingAnswer(3));
    assert_eq!(
        test(Ok(vec![(2, Allow), (3, Unknown)])),
        Failure::Unresolved(3)
    );
    assert_eq!(
        test(Ok(vec![(2, Allow), (2, Allow)])),
        Failure::DuplicateAnswer(2)
    );
    assert_eq!(
        test(Ok(vec![(2, Allow), (1, Deny)])),
        Failure::UnexpectedId(1)
    );
}

#[test]
fn two_batch_costs() {
    let ts: Vec<_> = (0..70)
        .map(|id| tweet(id, id, id, (80 - id) as f64))
        .collect();
    let page = compare_mode(&ts, 35, |_| true, true);
    report(
        "Bounded, all pass",
        70,
        &page,
        Cost {
            checked: 35,
            batches: 1,
            denied: 0,
            selections: 1,
        },
    );
    let page = compare_mode(&ts, 35, |id| id >= 20, true);
    report(
        "Bounded, first 20 denied",
        70,
        &page,
        Cost {
            checked: 70,
            batches: 2,
            denied: 20,
            selections: 2,
        },
    );
    let page = compare_mode(&ts, 35, |id| id < 34 || id == 69, true);
    report(
        "Bounded, 34 approvals then 35 denials and one approval",
        70,
        &page,
        Cost {
            checked: 70,
            batches: 2,
            denied: 35,
            selections: 3,
        },
    );
    let page = compare_mode(&ts, 1, |id| id == 69, true);
    report(
        "Bounded, one place, only last passes",
        70,
        &page,
        Cost {
            checked: 70,
            batches: 2,
            denied: 69,
            selections: 3,
        },
    );
    let same_thread = [tweet(0, 1, 1, 9.), tweet(1, 2, 2, 8.), tweet(2, 2, 2, 7.)];
    let page = compare_mode(&same_thread, 2, |id| id != 0, true);
    assert_eq!(ids(&page.tweets), [1]);
    report(
        "Bounded, recomputed winner was already approved",
        3,
        &page,
        Cost {
            checked: 2,
            batches: 1,
            denied: 1,
            selections: 2,
        },
    );
}
