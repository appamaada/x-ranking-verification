//! Selection on a fixed, already eligible snapshot. `score` is the standalone
//! score including individual adjustments, before repeat-author discounts.
//! The returned order is final. A later sort by score would undo the policy.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug)]
pub struct Tweet {
    /// Unique, fixed tie key within the snapshot. Lower values win ties.
    pub id: u64,
    pub author: u64,
    pub thread: u64,
    pub score: f64,
}

#[derive(Clone, Copy)]
struct Edge {
    author: usize,
    thread: usize,
}

struct Graph {
    /// One edge per tweet, in priority order. Parallel edges are fine.
    edges: Vec<Edge>,
    /// Indices into edges, grouped by author.
    outgoing: Vec<Vec<usize>>,
    threads: usize,
}

impl Graph {
    fn build(ranked: &[Tweet]) -> Self {
        let mut authors = BTreeMap::new();
        let mut threads = BTreeMap::new();
        let mut edges = Vec::with_capacity(ranked.len());
        let mut outgoing: Vec<Vec<usize>> = Vec::new();
        for (i, t) in ranked.iter().enumerate() {
            let author = *authors.entry(t.author).or_insert_with(|| {
                outgoing.push(Vec::new());
                outgoing.len() - 1
            });
            let next = threads.len();
            let thread = *threads.entry(t.thread).or_insert(next);
            outgoing[author].push(i);
            edges.push(Edge { author, thread });
        }
        Self {
            edges,
            outgoing,
            threads: threads.len(),
        }
    }

    /// Maximum number of additional distinct authors on unused threads in
    /// edges[start..], stopping once the requested number has been reached.
    fn capacity(
        &self,
        start: usize,
        need: usize,
        used_authors: &[bool],
        used_threads: &[bool],
    ) -> usize {
        if need == 0 {
            return 0;
        }
        const NONE: usize = usize::MAX;
        let mut owner = vec![NONE; self.threads];
        let mut partner = vec![NONE; self.outgoing.len()];
        let mut parent = vec![NONE; self.threads];
        let mut seen = vec![NONE; self.threads];
        let mut queue = Vec::new();
        let mut size = 0;
        // The matching is maximal in size among the authors processed so far.
        // Each new author can increase that size by at most one. A search
        // through alternating edges finds such an increase if one exists.
        'roots: for (root, &used) in used_authors.iter().enumerate() {
            if used {
                continue;
            }
            queue.clear();
            queue.push(root);
            let mut cursor = 0;
            while cursor < queue.len() {
                let author = queue[cursor];
                cursor += 1;
                for &i in &self.outgoing[author] {
                    if i < start {
                        continue;
                    }
                    let thread = self.edges[i].thread;
                    if used_threads[thread] || seen[thread] == root {
                        continue;
                    }
                    seen[thread] = root;
                    parent[thread] = author;
                    if owner[thread] != NONE {
                        queue.push(owner[thread]);
                        continue;
                    }
                    // Free thread. Walk back and reassign the alternating path.
                    let mut at = thread;
                    while at != NONE {
                        let a = parent[at];
                        owner[at] = a;
                        at = std::mem::replace(&mut partner[a], at);
                    }
                    size += 1;
                    if size == need {
                        break 'roots;
                    }
                    continue 'roots;
                }
            }
        }
        size
    }
}

/// Prefer as many distinct authors as possible up to `limit`, then the
/// lexicographically best matched tweets by descending score and ascending ID.
/// Fill spare places by score without ever repeating a conversation.
///
/// Panics on non-finite or negative scores and on repeated IDs. Eligibility,
/// thread keys and IDs must be fixed across any before/after comparison.
pub fn select(tweets: &[Tweet], limit: usize) -> Vec<Tweet> {
    let mut ids = BTreeSet::new();
    for t in tweets {
        assert!(
            t.score.is_finite() && t.score >= 0.0,
            "invalid standalone score"
        );
        assert!(ids.insert(t.id), "duplicate tweet ID");
    }
    if limit == 0 || tweets.is_empty() {
        return Vec::new();
    }

    let mut ranked = tweets.to_vec();
    ranked.sort_unstable_by(|a, b| {
        // Numeric comparison intentionally treats -0 and +0 as equal.
        b.score
            .partial_cmp(&a.score)
            .unwrap()
            .then_with(|| a.id.cmp(&b.id))
    });
    let graph = Graph::build(&ranked);
    let mut used_authors = vec![false; graph.outgoing.len()];
    let mut used_threads = vec![false; graph.threads];
    let limit = limit.min(graph.threads);
    let target = graph.capacity(0, limit, &used_authors, &used_threads);
    let mut result = Vec::with_capacity(limit);

    // Every decision preserves at least one size-target completion.
    for (i, &Edge { author, thread }) in graph.edges.iter().enumerate() {
        if result.len() == target {
            break;
        }
        if used_authors[author] || used_threads[thread] {
            continue;
        }
        used_authors[author] = true;
        used_threads[thread] = true;
        let need = target - result.len() - 1;
        if graph.capacity(i + 1, need, &used_authors, &used_threads) == need {
            result.push(ranked[i]);
        } else {
            used_authors[author] = false;
            used_threads[thread] = false;
        }
    }
    assert_eq!(result.len(), target);

    // If target < limit, every remaining thread is connected only to authors
    // already represented, or the matching could have been enlarged.
    for (i, e) in graph.edges.iter().enumerate() {
        if result.len() == limit {
            break;
        }
        if !used_threads[e.thread] {
            debug_assert!(used_authors[e.author]);
            result.push(ranked[i]);
            used_threads[e.thread] = true;
        }
    }
    assert_eq!(result.len(), limit);
    result
}
