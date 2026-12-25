//! Rust counterpart of ThreadChoice.Pointwise.bestPair.
//!
//! Preconditions: exactly two places, two authors A and B, and two threads
//! X and Y. All four tweets are eligible. Their fixed IDs 0, 1, 2, 3 mean
//! AX, AY, BX, BY, respectively. Scores are standalone nonnegative integers.
//! To compare an author's outcomes, keep this batch and the other author's
//! scores fixed and only increase scores belonging to the author in question.

/// Return two tweet IDs in display order. The author with the highest score
/// goes first, with A winning an author tie. If that author's two tweets tie,
/// prefer the higher remaining score for the other author. The diagonal
/// (AX, BY) wins a final tie. Comparisons are exact over the full u64 range.
pub fn best_pair([ax, ay, bx, by]: [u64; 4]) -> [usize; 2] {
    if bx.max(by) <= ax.max(ay) {
        if ay < ax || (ax == ay && bx <= by) {
            [0, 3]
        } else {
            [1, 2]
        }
    } else if bx < by || (by == bx && ay <= ax) {
        [3, 0]
    } else {
        [2, 1]
    }
}

#[cfg(test)]
mod choice;

#[cfg(test)]
mod tests {
    use super::{best_pair, choice};

    fn total(s: [u64; 4], [x, y]: [usize; 2]) -> u128 {
        u128::from(s[x]) + u128::from(s[y])
    }

    fn reference(s: [u64; 4]) -> [usize; 2] {
        // Enumerate all ordered choices, maximizing the stated priorities.
        [[0, 3], [3, 0], [1, 2], [2, 1]]
            .into_iter()
            .max_by_key(|&[x, y]| (s[x], x < 2, s[y], x == 0 || y == 0))
            .unwrap()
    }

    fn original(s: [u64; 4]) -> [usize; 2] {
        // Only used on small, exactly representable scores.
        let tweets: [_; 4] = std::array::from_fn(|i| choice::Tweet {
            id: i as u64,
            author: (i / 2) as u64,
            thread: (i % 2) as u64,
            score: s[i] as f64,
        });
        let page = choice::select(&tweets, 2);
        assert_eq!(page.len(), 2);
        [page[0].id as usize, page[1].id as usize]
    }

    #[test]
    fn examples_and_boundaries() {
        let tie = [10, 10, 9, 2];
        assert_eq!(original(tie), [0, 3]);
        assert_eq!(best_pair(tie), [1, 2]);
        assert_eq!(total(tie, original(tie)), 12);
        assert_eq!(total(tie, best_pair(tie)), 19);
        for s in [[10, 1, 9, 2], [10, 4, 9, 2]] {
            assert_eq!(best_pair(s), [0, 3]);
        }
        let m = u64::MAX;
        for (s, ids) in [
            ([0, 0, 0, 0], [0, 3]),
            ([m, m, m, m], [0, 3]),
            ([m - 1, m - 1, m, m], [3, 0]),
            ([m - 2, m - 1, m, m], [2, 1]),
            ([m, m - 1, m, 1], [0, 3]),
            ([0, m, m, m - 1], [1, 2]),
        ] {
            assert_eq!(best_pair(s), ids);
            assert_eq!(best_pair(s), reference(s));
        }
    }

    #[test]
    fn all_profiles_and_own_author_improvements() {
        // One traversal of the largest grid covers every smaller grid too.
        // Track the tight finite-grid bound separately for each cap.
        let mut tight = [false; 9];
        for mut code in 0_u64..9_u64.pow(4) {
            let s: [u64; 4] = std::array::from_fn(|_| {
                let score = code % 9;
                code /= 9;
                score
            });
            let page = best_pair(s);
            let [x, y] = page;
            assert_eq!(page, reference(s));
            assert_ne!(x / 2, y / 2);
            assert_ne!(x % 2, y % 2);
            assert!(s[x] >= s[y]);

            let kept = total(s, page);
            let best = total(s, [0, 3]).max(total(s, [1, 2]));
            assert!(total(s, original(s)) <= kept && kept <= best, "{s:?}");
            let max = *s.iter().max().unwrap();
            for cap in max.max(1)..=8 {
                let lhs = kept * u128::from(2 * cap - 1);
                let rhs = best * u128::from(cap);
                assert!(lhs >= rhs);
                tight[cap as usize] |= best > 0 && lhs == rhs;
            }

            for (rank, id) in page.into_iter().enumerate() {
                let j = 2 * (id / 2);
                for a in s[j]..=8 {
                    for b in s[j + 1]..=8 {
                        let mut t = s;
                        t[j] = a;
                        t[j + 1] = b;
                        let next = best_pair(t);
                        let new_rank = next.iter().position(|&i| i / 2 == id / 2).unwrap();
                        assert!(
                            new_rank <= rank && t[next[new_rank]] >= s[id],
                            "author {} on {s:?} -> {t:?}",
                            id / 2
                        );
                    }
                }
            }
        }
        assert!(tight[1..].iter().all(|&b| b));
    }
}
