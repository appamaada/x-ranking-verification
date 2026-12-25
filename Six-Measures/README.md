# Three slots, six gains

[Interactive experiment](Six-Measures.html) · [Selector and proof](Pareto.lean) · [End-to-end model](Examples.lean) · [Lean log](verification.txt) · [Rust log](replay.txt)

**There is a strict Pareto improvement on the six specified dimensions.** The most conservative rule never changes the modeled baseline unless it improves every group at once and preserves every rank’s original adjusted score. The rule sometimes changes the page. A different rule admits gains on tie-free inputs as well, at a possible cost in the adjusted score.

Two qualifications matter. We compare two algorithms on **the same input**. We do not assert that a person improving their tweet scores can never be hurt across inputs. The result also depends on the definition of relevance. We treat an individual tweet’s score after the reply adjustment as its standalone value. We never infer reader satisfaction from that number.

## The proof in one page

For a fixed pool of eligible tweets, protect page length and allow at most one tweet per thread. Start from the baseline page. Sort the pool by standalone relevance, breaking ties by lower ID. Scan that order, taking a tweet only if both its author and its thread are new. Stop at the page size or the end. Reject any proposal that is short or fails the checks below. Keep the original page whenever the test fails. This proposal is easy to compute but deliberately incomplete.

The conservative policy passes the following six tests strictly on every change.

| Group | Requirement | Tied example |
|---|---|---|
| Total relevance | Increase the standalone sum and the displayed-page value | 165.125 → 200 and 154.296875 → 200 |
| Representation | Increase the number of authors | 2 → 3 |
| Concentration | Lower both the sum of squared author shares (HHI) and the largest share | 5/9 → 3/9 and 2/3 → 1/3 |
| Spacing | Reduce adjacent pairs by the same author | 1 → 0 |
| First position | No incumbent disappears or moves later. Someone moves earlier | Alice 1 → 1, Bob 3 → 2 |
| Best displayed tweet | No incumbent’s best standalone value falls. Someone gains | Alice 95 → 95, Bob 41.25 → 52.5 |

The guard also protects standalone relevance at **every position**, plus groups 2 through 4 at **every prefix**. Its most conservative version preserves the exact adjusted score at each rank. An existing author may lose repeat impressions. For example, Alice loses her second tweet here. No claim is made about clicks, total impressions per author, contextual value of a conversation, exposure of a specific tweet, or subsequent reranking.

The key theorem is `Pareto.every_input` in [Examples.lean](Examples.lean). It covers any pool and page cap in the modeled baseline, including empty pages. The theorem `Pareto.strict_pareto` couples a guarantee for every feasible baseline with a concrete input on which the **same executable policy** improves all six groups. `Pareto.actual_preserving` checks the tie example using Lean kernel reduction. A strict gain on every input is impossible, as a singleton pool shows. Requiring every author to move strictly earlier is also impossible because someone starts first.

## The strongest example keeps X's entire score vector

Four candidates tie at 18.046875. Input order resolves the ties. They are listed in input order below. All candidates pass eligibility, all are followed, and only one representative of each thread can be selected. IDs label synthetic tweets. An original has the same ID as its thread.

| Tweet | Author | Thread | Raw | Standalone | Pool factor | Adjusted |
|---|---|---:|---:|---:|---:|---:|
| 101 | Alice | 101 | 95 | 95 | 1 | 95 |
| 102 | Alice | 102 | 28.875 | 28.875 | 0.625 | 18.046875 |
| 202 | Bob | 201 | 55 | 41.25 | 0.4375 | 18.046875 |
| 201 | Bob | 201 | 52.5 | 52.5 | 0.34375 | 18.046875 |
| 303 | Carol | 102 | 70 | 52.5 | 0.34375 | 18.046875 |
| 203 | Bob | 101 | 94 | 70.5 | 1 | 70.5 |
| 204 | Bob | 101 | 90 | 67.5 | 0.625 | 42.1875 |
| 301 | Carol | 101 | 96 | 72 | 1 | 72 |
| 302 | Carol | 101 | 92 | 69 | 0.625 | 43.125 |
| 304 | Carol | 101 | 88 | 66 | 0.4375 | 28.875 |

The baseline chooses **101, 102, 202**. The rule chooses **101, 201, 303**. Even the adjusted vector stays exactly **[95, 18.046875, 18.046875]**. Any function of that vector alone gives the same answer. The six metrics distinguish the pages. If every candidate’s adjusted score is distinct, preserving this vector forces the same page. This is proved by `Pareto.rigidity`. The frequency of useful ties in real traffic is unknown.

### What changes without ties

In the seven-tweet example, Bob and Carol each spend their first author slot on a reply to Alice’s strongest tweet. Alice wins that thread, yet both replies still affect the other scores.

| Ordered selection | Standalone scores | Standalone total | Displayed-page value | Sum of X’s adjusted scores |
|---|---|---:|---:|---:|
| Alice, Alice, Bob | 95, 70, 67.5 | 232.5 | 206.25 | 180.9375 |
| Alice, Bob, Carol | 95, 89, 69 | 253 | 253 | 177.0625 |

Bob’s best rises from 67.5 to 89. Alice retains 95. All six groups improve, and X’s adjusted total falls by 3.875. The conservative policy keeps the original page. The version without the frozen-score requirement accepts the proposal.

This phenomenon persists across parameters. [Parameters.lean](Parameters.lean) constructs a seven-tweet input for **each** rational reply multiplier 0 < w < 1 and second and third author multipliers 0 ≤ e < d ≤ 1, with first multiplier 1. The input depends on the multipliers. It proves which candidates win each thread, the six gains, the strictly lower frozen total and a standalone gain under every nonnegative attention profile giving position two or three positive weight. This family uses its own symbolic model of the seven roles. It does not claim that every pool admits an improvement.

## What the proof checks

- **Eligibility and baseline.** The proof starts with a fixed eligible pool, unique tweet IDs, nonnegative raw scores and fixed threads. The concrete model uses rational arithmetic, the reply factor 3/4, and the factor 1/4 + (3/4) × (1/2)^j at zero-based author rank j. The pool ranks each author by raw score. Stable adjusted-score order then determines the first representative of each thread. Within-author raw ties in Lean use lower ID. Our examples have no such ties. Live effects of shortlist truncation or filtering on the original pool ranks require carrying the original computed scores through the guard.
- **Displayed-page value.** Reapply the same multipliers to only the displayed tweets from each author, strongest standalone tweet first. This was our proposed diminishing-returns objective. X’s actual pool-adjusted values can differ substantially.
- **Exhaustive search.** `Pareto.complete` gives a decision procedure for the finite pool. It finds a qualifying alternative exactly when one exists. It can use the basic Pareto criterion (no losses and at least one gain), all-six gains with position protection, or all-six gains with the additional frozen-rank constraint. It may return the first qualifying alternative. It does not optimize the size of the gain. Enumeration is exponential in the worst case and suitable for small examples. The fast proposal does not rely on enumeration.
- **Reordering alone.** [Spacing.lean](Spacing.lean) proves a separate local swap for arbitrary lists. If A has already appeared, swapping the last two entries of B, B, A reduces adjacent repeats provided the following author is absent or different from B. Every author keeps the same ordered subsequence and first rank. If A’s count before the swap is no larger than B’s, HHI and maximum share cannot rise at any prefix. An extra comparison of the swapped tweets suffices to protect relevance for any nonincreasing position weights. The Rust order-only example preserves totals and does not satisfy this last optional condition.

| Pool | Legal ordered pages | Basic Pareto gains | All six plus position protection | Also preserve X’s adjusted score per rank |
|---|---:|---:|---:|---:|
| Seven, distinct scores | 72 | 8 | 1 | 0 |
| Ten, tied scores | 144 | 10 | 1 | 1 |

These counts come from [Run.lean](Run.lean), executing the verified definitions. The general theorems use no enumeration bound.

## Reproduce

Lean 4.34.0 through elan, Python 3 and a POSIX shell are sufficient. All Lean files use the standard library. The script builds in a temporary directory, audits the proofs for dependencies beyond Lean’s standard axioms and runs both exact searches.

```sh
./verify.sh
```

Open [the experiment](Six-Measures.html) locally to compare the examples and toggle the rank constraint. An optional check runs with Node 18 or newer.

```sh
node demo.mjs
```

The optional Rust replay requires Git, tar, sed, Rust edition 2024 and local checkouts containing [Feldman's pinned object](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) and [X's December 24 object](https://github.com/xai-org/x-algorithm/tree/303c941ad2758d42e51c1224782d25782e9dcdb6). Supply their paths in that order.

```sh
./replay.sh "$HOME/x-formalize" "$HOME/x-algorithm"
```

The script compiles selected published [scoring](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs), selection and [conversation filtering](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/filters/dedup_conversation_filter.rs) components with local substitutes for service dependencies and Feldman’s test weights. It retains the top-50 selector and cap of 35. Every candidate passes visibility, and the carousel and other rerankers are omitted. The replay compares explicit alternative pages independently of Lean. It neither proves Rust equivalence nor estimates impact in production.

The 483,888 checks cover 20,160 tie-free cases (7! permutations, two scoring paths, three or 35 displayed tweets), 48 order-only cases, 10,080 stable-order-compatible permutations of the eight-tweet thread-tie example and 453,600 compatible permutations of the ten-tweet rank-tie example. The last two use synthetic cached scores. Incompatible tie orders are excluded from those counts because they may choose a different baseline. These are variations of four examples, not independent samples of user timelines.
