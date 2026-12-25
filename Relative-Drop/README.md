# Can an improving author ever lose more than under X?

[Research notes and primary sources](X-Ranking-Evidence.md) · [Numerical proof](Relative.lean) · [General theorem](General.lean) · [Verification](verification.txt) · [Rust replay](replay.txt)

**No deterministic selector can simultaneously meet the following three requirements on every input.** This remains true even if we drop the separate protection for an author’s first position.

1. Match or beat the value of X's returned page on every input. We measure both pages with the same diminishing-returns score described below.
2. Keep every previously visible author visible when only their own scores increase.
3. On the exact same change, let the author's best displayed score fall by at most as much as it falls under X. Test this only when both rules show that author before and after the change.

If B is the best displayed standalone score, define the drop as max(0, B_before − B_after). The third requirement compares *drops*, not final levels. An implementation that makes the author better off initially and then gives them the same final result as X can violate it.

## Five tweets and four inputs

There are two threads. Each must contribute one tweet. Everyone is followed. Three standalone scores are fixed. Only the two indicated replies vary. In this table, reply scores already include the 75% individual factor.

| Candidate | Thread | P | Q | M | T |
|---|---|---:|---:|---:|---:|
| Sacha original | 1 | 56 | 56 | 56 | 56 |
| Ada reply | 1 | 54 | 54 | 54 | 54 |
| Dan reply | 1 | 36 | 30 | 36 | 36 |
| Dan original | 2 | 47 | 47 | 47 | 47 |
| Sacha reply | 2 | 24 | 45 | 45 | 51 |

P and Q are two different ways of reaching M. P → M raises only Sacha's reply. Q → M raises only Dan's reply. M → T raises only Sacha's reply again.

In the baseline each author’s highest raw score earns the first slot. A second tweet keeps 62.5% of its standalone score. Keep the highest resulting score per conversation. For our evaluation, use the displayed set and discount only actual repeats, assigning each author’s stronger standalone tweet the full multiplier. This is a proposed objective. The ranking code never states that it must maximize it.

| Input | X components select | Page value | What any matching rule must do |
|---|---|---:|---|
| P | Sacha 56 and Dan 47 | 103 | Keep both originals, the unique optimum |
| Q | Ada 54 and Dan 47 | 101 | Include Dan. Without him the maximum is 99 |
| M | Ada 54 and Sacha 45 | 99 | Preserve Sacha from P and Dan from Q. Their two replies total 81, forcing both originals worth 103 |
| T | Ada 54 and Sacha 51 | 105 | Choose this exact pair, the unique optimum |

So on M → T, Sacha's best displayed score under X goes from **45 to 51**. Under every rule satisfying the first two requirements it goes from **56 to 51**. Both rules show him at both inputs. We need no convention about the quality of an absent tweet. The best displayed score ends at the same value under both rules. The contradiction comes from how much each rule gave him at M.

A rule can satisfy all the protections on these four profiles if it accepts a shortfall of two points on at least one of them. Two is tight in these units. Always showing both originals gives 103 on each profile. This is a finite example, with no claimed two-point upper bound for other pools. The global impossibility persists for every rational reply multiplier and second-tweet multiplier strictly between zero and one. The scores of the counterexample change with the parameters.

## What remains achievable

If all three protections are comparisons with X, a simple conservative policy is possible. Use the independent-thread optimum on fixed pools in which every candidate has its own thread. Keep the baseline on the other pools. The choice of branch must be invariant under all permitted score increases. The independent branch has absolute protections, and the fallback inherits all of X's outcomes. This can improve the modeled value on some inputs, but preserves X's failures on others. It gives no universal absolute visibility guarantee. It also gives no guarantee of better reader satisfaction.

## Reproduce

Lean 4.34.0 via elan, Python 3.9+ and a POSIX shell are sufficient for the proofs and exact examples. Run from this directory.

```sh
./verify.sh
```

[Relative.lean](Relative.lean) uses raw replies. Its two changing fields are Sacha’s and Dan’s starting scores. [General.lean](General.lean) uses standalone scores and compares against the equivalent raw thresholds. The two files are self-contained. The checks allow only standard Lean axioms. [examples.py](examples.py) independently enumerates the 6⁴ complete assignments on P, Q, M and T. It also runs the exact matching selector on the examples. The Python solver is a research implementation, separate from the proof.

The optional replay requires git, tar, sed, Rust with edition 2024 support, and local repositories containing the two Git objects listed in NOTICE.

```sh
./replay.sh "$HOME/x-formalize" "$HOME/x-formalize/vendor/x-algorithm"
```

The second argument must contain the December 24, 2026 X commit listed in NOTICE. If your vendored copy is older, pass a separate checkout with that object. The script exports to a temporary directory. It does not update the checkouts.

We used X's selected scoring, top-50 selection and filtering components, with a final cap of 35. The harness uses Feldman's fixture weights and local infrastructure substitutes. Candidate scores are supplied directly or generated from a single synthetic predicted reply probability. Visibility allows all candidates, the carousel is disabled and additional ranking stages are omitted. The 1,920 five-tweet checks cover 4 profiles × 120 input orders × 2 score paths × 2 pool sizes. For larger pools, 33 distinct authors on fresh threads each have a positive fixed score. Their contributions cancel. An additional 60 checks cover the separate author-concentration examples. The logs show the six values in thread order, with S, D and A standing for Sacha, Dan and Ada. The tests concern synthetic inputs and selected components, without production traffic or any proof of binary equivalence.
