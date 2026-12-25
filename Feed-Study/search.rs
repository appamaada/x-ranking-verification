// Offline, dependency-free reference search. One canonical author pattern per line.
// Build with rustc --edition 2021 -O search.rs. No network or filesystem I/O.
use std::cmp::Reverse;
use std::io::{self, BufRead, Write};

const MAX: usize = 105;
const CAPS: [usize; 5] = [1, 2, 5, 10, 20];
const DEFAULT_LIMIT: usize = 50_000;

#[derive(Clone, Copy, Default)]
struct Stats {
    distinct: usize,
    peak: usize,
    squares: usize,
}

impl Stats {
    fn add(&mut self, count: &mut usize) {
        self.distinct += usize::from(*count == 0);
        self.squares += 2 * *count + 1;
        *count += 1;
        self.peak = self.peak.max(*count);
    }

    fn safe(self, original: Self) -> bool {
        self.distinct >= original.distinct
            && self.peak <= original.peak
            && self.squares <= original.squares
    }
}

#[derive(Clone)]
struct Plan {
    order: Vec<usize>, // 1-based original tweet IDs in output order
    gain: usize,
    gap: usize,
    moved: usize,
}

impl Plan {
    fn by_gain(&self) -> (usize, usize, Reverse<usize>) {
        (self.gain, self.gap, Reverse(self.moved))
    }

    fn by_spacing(&self) -> (usize, usize, Reverse<usize>) {
        (self.gap, self.gain, Reverse(self.moved))
    }
}

struct Search {
    // All internal ranks are zero-based. Only tweets from authors who recur
    // are marked. The other positions are immutable and each contributes one
    // to both distinct and squares, without changing the peak of any window
    // containing a marked position. Windows with no marks cannot change.
    ranks: Vec<usize>,
    authors: Vec<usize>,
    baseline: Vec<Vec<Stats>>,
    next: Vec<u128>, // next tweet of this author becomes available on placement
    first: u128,
    initial_gap: usize,
    due: Vec<u128>, // strict-gap pass only: last possible slot by tweet
    limit: usize,
    cap: usize,
    nodes: usize,
    prefix: Vec<usize>,
    current: Plan,
    best: Plan,
    spaced: Plan,
}

impl Search {
    fn new(input: &[usize], limit: usize) -> Self {
        let n = input.len();
        let mut counts = [0; MAX];
        for &a in input {
            counts[a] += 1;
        }
        let ranks: Vec<_> = (0..n).filter(|&i| counts[input[i]] > 1).collect();
        let authors: Vec<_> = ranks.iter().map(|&i| input[i]).collect();
        let m = ranks.len();
        let mut last = [None; MAX];
        let mut next = vec![0; m];
        let mut first = 0u128;
        let mut initial_gap = n;
        let mut baseline = Vec::with_capacity(m);
        for (i, &a) in authors.iter().enumerate() {
            if let Some(prev) = last[a] {
                next[prev] = 1u128 << i;
                initial_gap = initial_gap.min(ranks[i] - ranks[prev] - 1);
            } else {
                first |= 1u128 << i;
            }
            last[a] = Some(i);
            let mut row = vec![Stats::default(); i + 1];
            let mut stats = Stats::default();
            let mut counts = [0; MAX];
            for j in (0..=i).rev() {
                stats.add(&mut counts[authors[j]]);
                row[j] = stats;
            }
            baseline.push(row);
        }
        let mut current = Plan {
            order: (1..=n).collect(),
            gain: 0,
            gap: initial_gap,
            moved: 0,
        };
        let best = current.clone();
        let spaced = best.clone();
        current.gap = n;
        Self {
            ranks,
            authors,
            baseline,
            next,
            first,
            initial_gap,
            due: vec![0; m],
            limit,
            cap: 0,
            nodes: 0,
            prefix: vec![0; m],
            current,
            best,
            spaced,
        }
    }

    // Reject a prefix as soon as any newly determined window is worse.
    // Endpoints in unmarked stretches multiply the number of real windows
    // with the same marked subsequence, exactly as in Rolling-Windows.
    fn extend(&self, end: usize) -> Option<(usize, usize)> {
        let mut stats = Stats::default();
        let mut counts = [0; MAX];
        let mut gains = 0;
        let mut gap = self.current.gap;
        for start in (0..=end).rev() {
            let a = self.prefix[start];
            if a == self.prefix[end] && start < end {
                gap = gap.min(self.ranks[end] - self.ranks[start] - 1);
            }
            stats.add(&mut counts[a]);
            let old = self.baseline[end][start];
            if !stats.safe(old) {
                return None;
            }
            if stats.distinct > old.distinct {
                gains += if start == 0 {
                    self.ranks[0] + 1
                } else {
                    self.ranks[start] - self.ranks[start - 1]
                };
            }
        }
        let width = self
            .ranks
            .get(end + 1)
            .copied()
            .unwrap_or(self.current.order.len())
            - self.ranks[end];
        Some((gains * width, gap))
    }

    // Find the latest possible slot of each tweet if the minimum gap must
    // strictly increase. Work backwards within each author, temporarily
    // ignoring competition for slots across authors. This relaxation can
    // prove impossibility, but only a full witness can establish feasibility.
    fn decide_spacing(&mut self) -> bool {
        self.due.fill(0);
        let mut latest = [usize::MAX; MAX];
        for j in (0..self.ranks.len()).rev() {
            let a = self.authors[j];
            let allowed = |&i: &usize| {
                let fixed = self.first & (1u128 << i) != 0;
                let rank = self.ranks[i];
                (!fixed || i == j)
                    && rank.abs_diff(self.ranks[j]) <= self.cap
                    && rank + self.initial_gap + 2 <= latest[a]
            };
            let slot = if self.first & (1u128 << j) != 0 {
                Some(j).filter(allowed)
            } else {
                (0..self.ranks.len()).rev().find(allowed)
            };
            let Some(i) = slot else {
                return true;
            };
            latest[a] = self.ranks[i];
            self.due[i] |= 1u128 << j;
        }
        self.visit::<true>(0, self.first)
    }

    // 'ready' holds exactly the first unused tweet of each remaining author.
    // Return false only on budget exhaustion. Count attempted placements,
    // including those rejected by the diversity checks. In the decision pass
    // stop on the first witness with a strict spacing improvement.
    fn visit<const DECIDE: bool>(&mut self, i: usize, ready: u128) -> bool {
        if i == self.ranks.len() {
            if self.current.by_gain() > self.best.by_gain() {
                self.best.clone_from(&self.current);
            }
            if self.current.by_spacing() > self.spaced.by_spacing() {
                self.spaced.clone_from(&self.current);
            }
            return true;
        }
        let rank = self.ranks[i];
        let earliest = ready.trailing_zeros() as usize;
        if self.ranks[earliest] + self.cap < rank {
            return true;
        }
        let mut choices = if self.first & (1u128 << i) != 0 {
            1u128 << i
        } else {
            ready & !self.first
        };
        if DECIDE {
            let due = self.due[i] & ready;
            if due.count_ones() > 1 {
                return true;
            }
            if due != 0 {
                choices &= due;
            }
        }
        // If the earliest remaining tweet cannot wait for the next marked
        // position, then placing it here is the only possible continuation.
        if self
            .ranks
            .get(i + 1)
            .is_some_and(|&r| self.ranks[earliest] + self.cap < r)
        {
            choices &= 1u128 << earliest;
        }
        while choices != 0 {
            let j = choices.trailing_zeros() as usize;
            choices &= choices - 1;
            if self.ranks[j] > rank + self.cap {
                break;
            }
            if self.nodes >= self.limit {
                return false;
            }
            self.nodes += 1;
            let remaining = (ready ^ (1u128 << j)) | self.next[j];
            // Each remaining author has exactly one ready tweet. This also
            // determines the distinct count of the complementary suffix,
            // regardless of the yet-unknown order of those tweets.
            if i + 1 < self.ranks.len()
                && (remaining.count_ones() as usize)
                    < self.baseline[self.ranks.len() - 1][i + 1].distinct
            {
                continue;
            }
            self.prefix[i] = self.authors[j];
            if let Some((gain, gap)) = self.extend(i) {
                if DECIDE && gap <= self.initial_gap {
                    continue;
                }
                let old_gap = self.current.gap;
                self.current.gap = gap;
                self.current.gain += gain;
                self.current.moved += usize::from(i != j);
                self.current.order[rank] = self.ranks[j] + 1;
                let done = self.visit::<DECIDE>(i + 1, remaining);
                self.current.gap = old_gap;
                self.current.gain -= gain;
                self.current.moved -= usize::from(i != j);
                if !done || (DECIDE && self.spaced.gap > self.initial_gap) {
                    return done;
                }
            }
        }
        true
    }

    fn run(&mut self, output: &mut impl Write) -> io::Result<()> {
        write!(output, "[")?;
        for (index, cap) in CAPS.into_iter().enumerate() {
            self.cap = cap;
            self.nodes = 0;
            // Keep both incumbent witnesses, since all earlier caps are smaller.
            let exhaustive = self.visit::<false>(0, self.first);
            let nodes = self.nodes;
            self.nodes = 0;
            let spacing_decided =
                exhaustive || self.spaced.gap > self.initial_gap || self.decide_spacing();
            if index != 0 {
                write!(output, ",")?;
            }
            write!(
                output,
                r#"{{"cap":{},"exhaustive":{},"nodes":{},"order":{:?},"gain":{},"spacing_order":{:?},"spacing_decided":{},"spacing_nodes":{}}}"#,
                cap,
                exhaustive,
                nodes,
                self.best.order,
                self.best.gain,
                self.spaced.order,
                spacing_decided,
                self.nodes
            )?;
        }
        writeln!(output, "]")
    }
}

fn parse(line: &str) -> Option<Vec<usize>> {
    let mut input = Vec::new();
    for token in line.split_whitespace() {
        let a = token.parse::<usize>().ok()?.checked_sub(1)?;
        let i = input.len();
        if i >= MAX || a > i || (a < i && input[a] != a) {
            return None;
        }
        input.push(a);
    }
    (!input.is_empty()).then_some(input)
}

fn main() -> io::Result<()> {
    let mut args = std::env::args().skip(1);
    let limit = match args.next() {
        None => DEFAULT_LIMIT,
        Some(s) => s
            .parse()
            .map_err(|_| io::Error::other("expected an unsigned node budget"))?,
    };
    if args.next().is_some() {
        return Err(io::Error::other("expected at most one argument"));
    }
    let mut output = io::stdout().lock();
    for (i, line) in io::stdin().lock().lines().enumerate() {
        let input = parse(&line?).ok_or_else(|| {
            io::Error::other(format!("invalid first-position pattern on line {}", i + 1))
        })?;
        Search::new(&input, limit).run(&mut output)?;
    }
    Ok(())
}
