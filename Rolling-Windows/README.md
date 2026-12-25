# How far should a post move?

[Explore the feed](Rolling-Windows.html) · [Main theorems](Main.lean) · [Independent results](results.csv) · [Build log](verification.txt)

**A cap of ten ranks unlocks 656 of the 920 possible gains in this sample.** No cap between 11 and 42 can improve even one more window. The next and last step is 43. The choice of ten as a practical compromise is a judgment. The thresholds and attainable counts are exact.

## What was measured

One previously observed sequence of 105 consecutive posts from a signed-in X For You feed contained 100 authors. We use the posting account attached to each row as its author. Each position identifies a distinct tweet. If the author first appeared at position 34, their anonymous label is 34. Only five positions differ from their own labels.

| Original rank | 36 | 46 | 79 | 83 | 89 |
|---|---:|---:|---:|---:|---:|
| Author’s first rank | 34 | 1 | 35 | 1 | 26 |

This describes the whole input, without post text, handles, URLs or private scores. The calculation replays this sample offline. The observed sequence and its transcription are inputs to the proof. A refresh could give a different sequence.

## The exact trade-off

A window is any contiguous stretch of the 105 positions, from a single post through the entire feed. Compare identical endpoints before and after the change. These 5,565 windows overlap. A gain means strictly more distinct authors in that window. Count it once, regardless of the size of the increase. The other safeguards are the largest author share and the Herfindahl–Hirschman Index (HHI), the sum of squared author shares. Both should be small. For a fixed window length, comparing the largest count and sum of squared counts is equivalent, with no floating-point rounding.

| Maximum allowed movement per tweet | Windows gaining authors | Lower largest share | Lower HHI | 35-post windows with 35 authors | Fewest posts between repeats |
|---|---:|---:|---:|---:|---:|
| 0 through 5 | 0 | 0 | 0 | 38 / 71 | 1 |
| 6 through 9 | 120 | 72 | 126 | 38 / 71 | 1 |
| 10 through 42 | 656 | 576 | 662 | 48 / 71 | 11 |
| 43 or more | 920 | 840 | 926 | 56 / 71 | 19 |

No winning plan makes **any** window worse on any of the three metrics. Counts in the middle columns overlap, so they cannot be added. Lean checks the exact counts of windows gaining authors and the 35-post results, the minimum spacing, and all three pointwise guarantees. Python and the interactive demo also count the strict decreases in largest share and HHI.

**An example.** Positions 34–36 begin with authors 34, 35, 34. The ten-rank plan shows authors 34, 35, 1. The repeat post from author 34 moves to rank 46. The closest pair in the feed now has eleven intervening posts. At a six-rank cap the shortest stretch gaining an author has 38 posts, so a study looking only at 35-post windows would miss this first step.

### The actual moves

The numbers below are **new ranks** for each original tweet. Every other post stays in its original position. The CSV looks in the reverse direction, giving the original tweet ID at each new rank.

| Cap | Tweet 36 | Tweet 46 | Tweet 79 | Tweet 83 | Tweet 89 |
|---|---:|---:|---:|---:|---:|
| 0 | 36 | 46 | 79 | 83 | 89 |
| 6 | 36 | 46 | 79 | 89 | 83 |
| 10 | 46 | 36 | 83 | 89 | 79 |
| 43 | 79 | 36 | 83 | 89 | 46 |

The earlier three-post cycle moved 36→89, 46→36 and 89→46. It gained authors in 904 windows. The new five-post plan reaches 920 with less maximum movement, while keeping the same minimum spacing of 19. Optimizing the worst gap alone left room to improve.

## What “optimal” means

Keep all 105 tweets exactly once. Fix every author’s first position, preserve the order of every author’s posts, and bound the absolute displacement of **each tweet** by the chosen number of ranks. A candidate cannot use posts outside this sample. We place no further safety requirement on competitors for the sample theorem.

For **each** allowed displacement, one explicit ordering matches or beats **every** permitted competitor in **every** window simultaneously on all three diversity metrics. Even an alternative that sacrifices nine windows to help one cannot beat it on that one window. The original order is always allowed, so safety follows. This conclusion needs no weights on different window lengths or starting positions.

The reverse question is also solved. To gain authors in at least 1–120 windows takes at least six ranks of freedom. For 121–656 it takes ten. For 657–920 it takes 43. Larger targets are impossible. In each case a safe choice attains the bound.

### Why the search is complete

1. Preserving first appearances and author order fixes 100 original tweets. Only five later posts can move. Two belong to the same author, so only 60 of 120 permutations preserve author order. At unlimited displacement 16 also pass all safety checks.
2. There are only nine positions occupied by recurring authors. Other authors contribute identically to each window. Moving each window boundary down to the closest marked endpoint or zero keeps the four recurring-author counts unchanged. The proof checks every combination of these boundaries and lifts the comparisons back to all intervals.
3. For each constant part of the curve, the winner is affordable at the lower end and dominates every competitor allowed at the upper end. No possible move exceeds 53. Lean also counts the actual intervals directly to establish the reported gains.
4. An independent Python implementation constructs each candidate order and counts the authors of all 5,565 windows directly. It never uses the compressed endpoint grid. The interactive display uses the four certified plans and recomputes their statistics in JavaScript.

## What generalizes

For any finite ordered list of distinct tweet IDs and an author function, the reference solver maximizes the number of windows gaining authors subject to the same displacement and author rules and no window getting worse on any of the three metrics. The identity ranking guarantees feasibility. The best count never decreases as the cap grows. This exhaustive solver has factorial worst-case cost. The 105-post proof separately exploits the small number of repeated authors to make certification practical.

**There need not be a winner on every window at once.** For the six-post feed A B C C B A with a cap of one, swapping tweets 5 and 6 helps positions 2–5. Swapping 4 and 5 helps positions 3–4. Both are safe and optimal by the count of gains. No feasible plan helps both stretches. The counterexample and general solver are both checked in Lean.

## Scope of the conclusion

The feed already had zero adjacent repeats. Our earlier strict six-way improvement criterion therefore cannot be met on this sample. This experiment adds rolling-window metrics. The same tweets and fixed per-author order preserve the full-feed sum of fixed tweet scores, each author’s best displayed tweet and the earlier order-independent diminishing-returns value. A cap on movement does not bound the change in score at a position, attention or impressions. A reader who stops early can see different tweets.

The experiment does not observe X’s raw candidates, internal scoring, thread constraints or server batch boundaries. Treating each visible row as movable can separate conversation context. The analysis covers intervals fully inside the captured sequence. A single personalized snapshot cannot establish a platform-wide frequency, a benefit to readers or equivalence to production Rust. None of the 5,565 windows is an independent feed sample.

## Verification guide

Run the following from the extracted directory with elan, Lean 4.34.0 and Python 3.9 or later. No mathlib or Python packages are needed. The script builds in a temporary directory, treats warnings as errors, checks the axiom reports, runs the Lean evaluator and verifies the Python CSV.

```sh
./verify.sh
```

For the independent replay alone use `python3 -B replay.py --check`. The optional viewer works offline. Run `node check-demo.mjs` to test the display calculations with Node.js. The browser interface and the Python implementation are independently tested software outside the Lean proof.

| Source | What to inspect |
|---|---|
| [Main.lean](Main.lean) | Rolling.pointwise, all_windows_safe, exact_tradeoff and minimum_displacement on the full ranking, using direct frequencies |
| [Spacing.lean](Spacing.lean) | clear_winner and spacing_optimal prove the tight repeat-free lengths 2, 12 and 20 |
| [Reduction.lean](Reduction.lean) | The author data, permitted permutations, five movable slots and exact displacement equivalence |
| [Semantics.lean](Semantics.lean) | Equality of the compressed evaluator to direct counting over all original tweets and authors |
| [Windows.lean](Windows.lean) | The four plans, exact metrics and endpoint reduction |
| [Frontier.lean](Frontier.lean) | Coverage of all caps and comparison against every eligible alternative |
| [Counts.lean](Counts.lean) | Numerical bounds, exact inverse and count of windows |
| [Arbitrary.lean](Arbitrary.lean) and [Optimizer.lean](Optimizer.lean) | General finite solver and proofs of completeness and optimality |
| [Counterexample.lean](Counterexample.lean) | Two incompatible per-window gains on six posts |
| [Audit.lean](Audit.lean) and [verification.txt](verification.txt) | Thirty axiom reports. Only standard Lean axioms occur. No unproved placeholders or native decision oracle are used. |
