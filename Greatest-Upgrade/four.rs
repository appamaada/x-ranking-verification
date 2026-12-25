//! Executable counterpart of Proof/Upgrade.lean.
//! Build with rustc --edition 2024 -O four.rs. Run without arguments for
//! assertions, or use --fixtures for three ordered ID lists per input line.
//! All eight scores are nonnegative integers at most 2^53, so conversion
//! to the original selector's f64 preserves comparisons exactly.

mod best_pair;
mod choice;

use best_pair::best_pair;
use choice::{Tweet, select};
use std::cmp::Reverse;
use std::io::{self, BufRead};

type Scores = [u64; 8];
type Page = [usize; 4];
type Results = [Page; 3];

// The four unordered ways to fill all four places with different authors
// and threads, written in author order.
const LEGAL: [Page; 4] = [[0, 3, 4, 7], [0, 3, 5, 6], [1, 2, 4, 7], [1, 2, 5, 6]];

fn trigger(s: Scores) -> bool {
    s[0] == s[1] && s[2] < s[0] && s[3] < s[2] && s[4..].iter().all(|&x| x <= (s[2] - s[3]) / 2)
}

fn priority(s: Scores, id: usize) -> (Reverse<u64>, usize) {
    (Reverse(s[id]), id)
}

fn ordered(s: Scores, mut p: Page) -> Page {
    p.sort_unstable_by_key(|&id| priority(s, id));
    p
}

fn policy(s: Scores, enabled: bool) -> Page {
    let [a, b] = best_pair(s[..4].try_into().unwrap());
    let [c, d] = if enabled && trigger(s) {
        [1, 2]
    } else {
        best_pair(s[4..].try_into().unwrap())
    };
    ordered(s, [a, b, 4 + c, 4 + d])
}

fn results(s: Scores) -> Results {
    assert!(s.iter().all(|&x| x <= 1 << 53));
    let tweets: [Tweet; 8] = std::array::from_fn(|i| Tweet {
        id: i as u64,
        author: (i / 2) as u64,
        thread: (2 * (i / 4) + i % 2) as u64,
        score: s[i] as f64,
    });
    let base = select(&tweets, 4);
    assert_eq!(base.len(), 4);
    let tc = std::array::from_fn(|i| base[i].id as usize);
    [tc, policy(s, false), policy(s, true)]
}

fn sum(s: Scores, p: Page) -> u64 {
    p.into_iter().map(|i| s[i]).sum()
}

fn visible(s: Scores, p: Page, author: usize) -> (usize, u64) {
    let pos = p.iter().position(|&i| i / 2 == author).unwrap();
    (pos + 1, s[p[pos]])
}

fn check_page(s: Scores, out: Results) {
    let options = LEGAL.map(|p| ordered(s, p));
    // Independent enumeration checks the original lexicographic selector.
    let lex = options.iter().min_by_key(|p| p.map(|i| priority(s, i)));
    assert_eq!(lex, Some(&out[0]), "{s:?}");
    for p in out {
        // This verifies fill, one per thread, all prefix author counts, and
        // display order including tie IDs, using the enumerated alternatives.
        assert!(options.contains(&p), "{s:?} {p:?}");
        assert!(sum(s, p) >= sum(s, out[0]), "{s:?} {p:?}");
    }
    if !trigger(s) {
        assert_eq!(out[1], out[2]);
    }
}

fn check_change(s: Scores, t: Scores, old: Results, new: Results, a: usize) {
    for (p, q) in old.into_iter().zip(new) {
        let (rank, score) = visible(s, p, a);
        let (next_rank, next_score) = visible(t, q, a);
        assert!(
            next_rank <= rank && next_score >= score,
            "author {a} on {s:?} -> {t:?}, pages {p:?} -> {q:?}"
        );
    }
}

fn witness() {
    let s = [22, 22, 21, 1, 10, 1, 9, 2];
    let t = [22, 22, 21, 1, 10, 4, 9, 2];
    let old = results(s);
    let new = results(t);
    check_change(s, t, old, new, 2);
    assert_eq!(old, [[0, 4, 7, 3], [1, 2, 4, 7], [1, 2, 6, 5]]);
    assert_eq!(new, old);
    assert_eq!(old.map(|p| sum(s, p)), [35, 55, 53]);
    assert_eq!(new.map(|p| sum(t, p)), [35, 55, 56]);
    for (scores, out, which) in [(s, old, 1), (t, new, 2)] {
        check_page(scores, out);
        let top = LEGAL.map(|p| sum(scores, p)).into_iter().max().unwrap();
        let best: Vec<_> = LEGAL
            .into_iter()
            .filter(|&p| sum(scores, p) == top)
            .map(|p| ordered(scores, p))
            .collect();
        assert_eq!(best, [out[which]]);
    }
    assert_eq!(visible(s, old[1], 2), (3, 10));
    assert_eq!(visible(t, new[2], 2), (4, 4));
    println!("Witness totals (Thread Choice, local, conditional) 35 55 53 -> 35 55 56.");
    println!("Choosing each unique best assignment would drop author 2's displayed score 10 -> 4.");
}

// Traverse all combinations and all strict changes to one author's pair of
// scores (one or both may rise). Mixed-radix indexing reuses cached pages.
fn grid(label: &str, values: [&[u64]; 8]) {
    let mut size = 1;
    let stride: [usize; 8] = std::array::from_fn(|i| {
        let start = size;
        assert!(values[i].windows(2).all(|pair| pair[0] < pair[1]));
        size *= values[i].len();
        start
    });
    let mut cases = Vec::with_capacity(size);
    let (mut changes, mut entered, mut exited, mut active) = (0_u64, 0, 0, 0);
    for n in 0..size {
        let s = std::array::from_fn(|i| values[i][n / stride[i] % values[i].len()]);
        let out = results(s);
        check_page(s, out);
        active += u64::from(trigger(s));
        cases.push((s, out));
    }
    for (n, &(s, old)) in cases.iter().enumerate() {
        for a in 0..4 {
            let i = 2 * a;
            let x = n / stride[i] % values[i].len();
            let y = n / stride[i + 1] % values[i + 1].len();
            for u in x..values[i].len() {
                for v in y..values[i + 1].len() {
                    let next = n + (u - x) * stride[i] + (v - y) * stride[i + 1];
                    if next == n {
                        continue;
                    }
                    let (t, new) = cases[next];
                    check_change(s, t, old, new, a);
                    changes += 1;
                    entered += u64::from(!trigger(s) && trigger(t));
                    exited += u64::from(trigger(s) && !trigger(t));
                }
            }
        }
    }
    assert!(active > 0 && entered > 0 && exited > 0);
    println!(
        "{label} passed {size} profiles, {changes} strict changes, {active} active profiles, {entered} entries and {exited} exits."
    );
}

fn encode(p: Page) -> String {
    p.map(|i| char::from(b'0' + i as u8)).into_iter().collect()
}

fn fixtures() {
    for line in io::stdin().lock().lines() {
        let scores: Vec<u64> = line
            .unwrap()
            .split_whitespace()
            .map(|v| v.parse().expect("invalid score"))
            .collect();
        let s: Scores = scores.try_into().expect("expected eight scores");
        let out = results(s);
        check_page(s, out);
        println!("{}", out.map(encode).join(" "));
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("--fixtures") => fixtures(),
        None => {
            witness();
            grid("Scores 0 through 4", [&[0, 1, 2, 3, 4]; 8]);
            grid(
                "Thresholds around the witness",
                [
                    &[21, 22, 23],
                    &[21, 22, 23],
                    &[20, 21, 22],
                    &[0, 1, 2],
                    &[9, 10, 11],
                    &[0, 1, 4, 9, 10, 11],
                    &[8, 9, 10, 11],
                    &[0, 2, 9, 10, 11],
                ],
            );
        }
        Some(_) => panic!("expected no arguments or --fixtures"),
    }
}
