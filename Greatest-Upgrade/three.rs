//! Executable counterpart of Proof/ThreeSorted.lean.
//! Build with rustc --edition 2024 -O three.rs. Run without arguments for
//! assertions, or use --fixtures for three ordered ID lists per input line.
//! All scores are integers in [0, 2^53] so the original f64 selector sees
//! exactly the same priorities as the integer model.

mod choice;
use choice::{Tweet, select};
use std::cmp::Reverse;
use std::io::{self, BufRead};

type Scores = [u64; 7];
type Page = [usize; 3];
type Results = [Page; 3];

// AX, AY, BX, BY, BZ, CX, CZ. Every legal assignment covers all authors.
const AUTHOR: [usize; 7] = [0, 0, 1, 1, 1, 2, 2];
const THREAD: [usize; 7] = [0, 1, 0, 1, 2, 0, 2];
const U: Page = [0, 3, 6];
const V: Page = [1, 2, 6];
const W: Page = [1, 4, 5];
const LEGAL: [Page; 3] = [U, V, W];

fn trigger(s: Scores) -> bool {
    s[0] == s[1] && s.iter().all(|&x| x <= s[0])
}

fn priority(s: Scores, id: usize) -> (Reverse<u64>, usize) {
    (Reverse(s[id]), id)
}

fn ordered(s: Scores, mut p: Page) -> Page {
    p.sort_unstable_by_key(|&id| priority(s, id));
    p
}

fn choose(s: Scores, q: bool) -> Page {
    if !q {
        return if s[3] <= s[2] { V } else { U };
    }
    if s[2] < s[3] || s[2] <= 5 {
        U
    } else if s[6] <= s[3] || 5 < s[4] || (s[5] <= s[4] && s[6] <= s[4]) {
        V
    } else if s[3] <= s[4] && s[4] < s[5] && s[6] <= s[5] {
        W
    } else {
        U
    }
}

fn results(s: Scores) -> Results {
    assert!(s.iter().all(|&x| x <= 1 << 53));
    let tweets: [Tweet; 7] = std::array::from_fn(|i| Tweet {
        id: i as u64,
        author: AUTHOR[i] as u64,
        thread: THREAD[i] as u64,
        score: s[i] as f64,
    });
    let base = select(&tweets, 3);
    assert_eq!(base.len(), 3);
    let tc = std::array::from_fn(|i| base[i].id as usize);
    let feed = |q| {
        if !trigger(s) {
            return tc;
        }
        let [a, b, c] = choose(s, q);
        if s[c] <= s[b] { [a, b, c] } else { [a, c, b] }
    };
    [tc, feed(false), feed(true)]
}

fn sum(s: Scores, p: Page) -> u64 {
    p.into_iter().map(|i| s[i]).sum()
}

fn visible(s: Scores, p: Page, author: usize) -> (usize, u64) {
    let pos = p.iter().position(|&i| AUTHOR[i] == author).unwrap();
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
        for a in 0..3 {
            assert!(
                visible(s, p, a).1 >= visible(s, out[0], a).1,
                "author {a} loses score at {s:?} with {p:?}"
            );
        }
    }
    if !trigger(s) {
        assert_eq!(out, [out[0]; 3]);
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
    let s = [20, 20, 10, 0, 1, 9, 2];
    let t = [20, 20, 10, 0, 4, 9, 2];
    let old = results(s);
    let new = results(t);
    check_change(s, t, old, new, 1);
    assert_eq!(old, [[0, 6, 3], [1, 2, 6], [1, 5, 4]]);
    assert_eq!(new, old);
    assert_eq!(old.map(|p| sum(s, p)), [22, 32, 30]);
    assert_eq!(new.map(|p| sum(t, p)), [22, 32, 33]);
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
    assert_eq!(visible(s, old[1], 1), (2, 10));
    assert_eq!(visible(t, new[2], 1), (3, 4));
    println!("Witness totals (Thread Choice, false, true) 22 32 30 -> 22 32 33.");
    println!("Switching to the new best assignment drops B from second to third and from 10 to 4.");
}

// Traverse all combinations and all strict changes to one author's scores.
// Mixed-radix indexing reuses cached pages.
fn grid(label: &str, values: [&[u64]; 7]) {
    let mut size = 1;
    let stride: [usize; 7] = std::array::from_fn(|i| {
        let start = size;
        assert!(values[i].windows(2).all(|pair| pair[0] < pair[1]));
        size *= values[i].len();
        start
    });
    let mut cases = Vec::with_capacity(size);
    let mut which = [0usize; 3];
    let (mut changes, mut entered, mut exited, mut active) = (0_u64, 0, 0, 0);
    for n in 0..size {
        let s = std::array::from_fn(|i| values[i][n / stride[i] % values[i].len()]);
        let out = results(s);
        check_page(s, out);
        active += u64::from(trigger(s));
        if trigger(s) {
            let j = LEGAL.iter().position(|&p| p == choose(s, true)).unwrap();
            which[j] += 1;
        }
        cases.push((s, out));
    }
    for (n, &(s, old)) in cases.iter().enumerate() {
        let start = |i: usize| n / stride[i] % values[i].len();
        let delta = |i: usize| (start(i)..values[i].len()).map(move |d| (d - start(i)) * stride[i]);
        for (author, i) in [0, 2, 5].into_iter().enumerate() {
            for dx in delta(i) {
                for dy in delta(i + 1) {
                    // Only B has a third tweet.
                    let nz = if author == 1 {
                        values[4].len() - start(4)
                    } else {
                        1
                    };
                    for z in 0..nz {
                        let next = n + dx + dy + z * stride[4];
                        if next == n {
                            continue;
                        }
                        let (t, new) = cases[next];
                        check_change(s, t, old, new, author);
                        changes += 1;
                        entered += u64::from(!trigger(s) && trigger(t));
                        exited += u64::from(trigger(s) && !trigger(t));
                    }
                }
            }
        }
    }
    assert!(active > 0 && entered > 0 && exited > 0);
    if values[2].last().unwrap() > &5 {
        assert!(which.iter().all(|&v| v > 0));
    }
    println!(
        "{label} passed {size} profiles, {changes} strict changes, {active} active profiles (U,V,W = {which:?}), {entered} entries and {exited} exits."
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
        let s: Scores = scores.try_into().expect("expected seven scores");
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
            grid("Scores 0 through 5", [&[0, 1, 2, 3, 4, 5]; 7]);
            let a: &[u64] = &[9, 10, 20, 21];
            let b: &[u64] = &[0, 4, 5, 6, 9, 10, 20];
            grid(
                "Tie and threshold cases",
                [a, a, b, b, &[0, 1, 4, 5, 6, 9, 10, 20], b, b],
            );
        }
        Some(_) => panic!("expected no arguments or --fixtures"),
    }
}
