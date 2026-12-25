//! Batch eligibility checks for one fixed snapshot. No cross-request caching.
//! Only the final checked page is returned. The callback sees IDs in numeric order.

use crate::choice::{Tweet, select};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Verdict {
    Allow,
    Deny,
    Unknown,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Failure<E> {
    DuplicateId(u64),
    InvalidScore(u64),
    Transport(E),
    UnexpectedId(u64),
    DuplicateAnswer(u64),
    MissingAnswer(u64),
    Unresolved(u64),
}

#[derive(Default, Debug, Eq, PartialEq)]
pub struct Cost {
    pub selections: usize,
    pub batches: usize,
    pub checked: usize,
    pub denied: usize,
}

#[derive(Debug)]
pub struct Page {
    pub tweets: Vec<Tweet>,
    pub cost: Cost,
}

/// Recompute the entire selection after any denial. The callback must serve
/// stable per-ID decisions from one snapshot. It may return answers in any order.
/// Unknown or malformed results abort the page, including any previous approvals.
pub fn select_deferred<E>(
    tweets: &[Tweet],
    limit: usize,
    check: impl FnMut(&[u64]) -> Result<Vec<(u64, Verdict)>, E>,
) -> Result<Page, Failure<E>> {
    run(tweets, limit, check, Retry::WinnersOnly)
}

/// At most two calls. If the second provisional page still needs checks,
/// request all remaining unverified IDs together, possibly more than limit.
/// The same stable-snapshot and fail-closed requirements apply.
pub fn select_two_batches<E>(
    tweets: &[Tweet],
    limit: usize,
    check: impl FnMut(&[u64]) -> Result<Vec<(u64, Verdict)>, E>,
) -> Result<Page, Failure<E>> {
    run(tweets, limit, check, Retry::AllRemaining)
}

enum Retry {
    WinnersOnly,
    AllRemaining,
}

fn run<E>(
    tweets: &[Tweet],
    limit: usize,
    mut check: impl FnMut(&[u64]) -> Result<Vec<(u64, Verdict)>, E>,
    retry: Retry,
) -> Result<Page, Failure<E>> {
    let mut ids = BTreeSet::new();
    for t in tweets {
        if !ids.insert(t.id) {
            return Err(Failure::DuplicateId(t.id));
        }
        if !t.score.is_finite() || t.score < 0.0 {
            return Err(Failure::InvalidScore(t.id));
        }
    }

    let mut remaining = tweets.to_vec();
    let mut approved = BTreeSet::new();
    let mut cost = Cost::default();
    loop {
        cost.selections += 1;
        let proposed = select(&remaining, limit);
        let mut pending: Vec<_> = proposed
            .iter()
            .map(|t| t.id)
            .filter(|id| !approved.contains(id))
            .collect();
        if pending.is_empty() {
            return Ok(Page {
                tweets: proposed,
                cost,
            });
        }

        if matches!(retry, Retry::AllRemaining) && cost.batches > 0 {
            // The first denial has already triggered recomputation. We only
            // reach this point when the new page has an unchecked winner.
            pending = remaining
                .iter()
                .map(|t| t.id)
                .filter(|id| !approved.contains(id))
                .collect();
        }
        pending.sort_unstable();
        cost.batches += 1;
        cost.checked += pending.len();
        let answers = check(&pending).map_err(Failure::Transport)?;
        let mut unanswered: BTreeSet<_> = pending.iter().copied().collect();
        let mut denied = BTreeSet::new();
        for (id, verdict) in answers {
            if !unanswered.remove(&id) {
                return Err(if pending.binary_search(&id).is_ok() {
                    Failure::DuplicateAnswer(id)
                } else {
                    Failure::UnexpectedId(id)
                });
            }
            match verdict {
                Verdict::Allow => {
                    approved.insert(id);
                }
                Verdict::Deny => {
                    denied.insert(id);
                }
                Verdict::Unknown => return Err(Failure::Unresolved(id)),
            }
        }
        if let Some(&id) = unanswered.first() {
            return Err(Failure::MissingAnswer(id));
        }
        if denied.is_empty() {
            return Ok(Page {
                tweets: proposed,
                cost,
            });
        }

        // Every unsuccessful pass removes at least one ID permanently.
        cost.denied += denied.len();
        remaining.retain(|t| !denied.contains(&t.id));
    }
}
