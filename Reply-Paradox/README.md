# The Reply Paradox

**Can making one post more appealing push its author from first place to 101st?** Yes, in the published X scorer. We reproduced the drop by increasing one predicted probability by a single representable step. A change to the order in which the scorer assigns diversity discounts prevents this reversal under the assumptions below.

[Open the offline game](Reply-Paradox.html) · [Read the patch](patches/score-order.patch) · [View the test run](verification.txt)

This project builds on [Asher Feldman’s formalization](https://asherfeldman.com/blog/x-algorithm/) of [X’s December 11 snapshot](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/xai-value-model/scoring.rs#L440-L492). All the posts and predictions here are synthetic. We measure score rank before later filtering and reranking. We do not know X’s production settings, how often this occurs or whether X intended it.

## The game

Pick one of three posts. I get second pick. Whatever you choose, I win.

| Post | Author | Type | Base score |
|---|---|---|---:|
| A | Sacha | Reply | 9 |
| B | Sacha | Original | 8 |
| C | Ada | Original | 7 |

You follow both authors. A reply keeps 75% of its score. When two of one author’s posts compete, the one with the lower base score keeps 62.5% for diversity. Both discounts can apply to the same post.

| Two candidates submitted | Scores in that order | Winner |
|---|---:|:---:|
| A and B | 6.75 and 5 | A |
| B and C | 8 and 7 | B |
| C and A | 7 and 6.75 | C |

The trick is that B scores 5 against A and 8 against C. Submit all three together and the order is C, A, B. Each sort is consistent. The cycle appears across separate requests.

With A earlier than B in the original input, the exact condition for this cycle is **0.75A < C < B ≤ A**. The non-strict endpoint comes from stable sorting. The proof also covers pairs drawn from arbitrary finite collections under the revised rule.

## Why the first slot matters

Suppose Sacha’s original starts at 8. His reply improves from 7.9 to 8.1. Ada’s post stays at 7.

| Reply base | Sacha’s reply | Sacha’s original | Ada | Winner |
|---:|---:|---:|---:|---|
| 7.9 | 3.703125 | 8 | 7 | Sacha |
| 8.0, reply first on ties | 6 | 5 | 7 | Ada |
| 8.1 | 6.075 | 5 | 7 | Ada |

The reply takes the undiscounted diversity slot before the scorer applies the reply’s own penalty. The original drops from 8 to 5. The improved reply cannot make up the difference.

**The 25% loss at the tie is the worst possible in the exact model.** Let M be the largest old base score for that author. Their previous best final score was at most M. If each old base score has a weakly larger counterpart, the new first post has base at least M. It gets a diversity multiplier of 1 and an individual multiplier of at least 0.75. Its final score is therefore at least 0.75 M. This bound holds for any number of posts under the stated range of individual multipliers. With the opposite tie order, the drop happens just above equality.

The loss in rank depends on how many other authors fit in that gap. There is no comparable 25% bound on rank.

## Reproducing it from probabilities

The game uses simple base scores. We also ran a fresh-input example without cached scores. A post being a reply and the viewer being *predicted to reply* are different inputs. We fixed the former, varied only the latter for A and supplied no other prediction heads. B gets 8%. One hundred originals by one hundred other followed authors get 7% each. Their scores stay at 0.351, rounded for display.

| Probability for A | A’s score | B’s score | Best rank for Sacha | Rank after patch |
|---:|---:|---:|---:|---:|
| 7.9% | 0.185625 | 0.401 | 1 | 1 |
| 8.1% | 0.3045 | 0.250625 | 101 | 1 |

The same jump occurs between the adjacent binary64 inputs `0.07999999999999999` and `0.08` when A precedes B. The 7.9% to 8.1% example shows the effect also occurs away from ties. Rank is one plus the number of strictly higher scores.

## The proposed change

Give the first diversity slot to the post that would score highest on its own. For each post let s denote its base score after earlier adjustments, w its individual multiplier, and k its zero-based position among posts by the same author.

| | Published | Proposed |
|---|---|---|
| Key used to assign k | s | s × w |
| Diversity multiplier d(k) | ¼ + ¾ × ½ᵏ | Same |
| Final calculation | (s × d(k)) × w | Same |

The patch preserves the final multiplication order to avoid gratuitous floating-point changes. It adds one temporary vector of keys when diversity is enabled on the post-offset path. The default path uses the individual multiplier. If separate engagement and dwell-time factors are active, it uses the standalone class-adjusted score instead. The alternate pre-offset path stays untouched. The class-factor branch has Rust tests, including X’s existing neutral-factor parity test. The universal Lean results cover the no-class-factor path. The two neutral calculations can differ in their last bit because the multiplication orders differ.

For nonnegative scores and fixed individual factors, an author’s revised best score equals the largest individual score. One post attains it and every other post is bounded above by its own individual score. Raising a base score can therefore never lower the author’s best score. When rivals stay fixed this also prevents a decline in best competition rank. A particular post can still lose points to another post by the same author.

### What diversity means here

The proof preserves **the entire sequence of diversity multipliers per author**, including the floor. It does not preserve the number of authors in every top-k list.

| Post | Base | Published | Proposed |
|---|---:|---:|---:|
| Sacha, original | 10 | 10 | 10 |
| Sacha, reply | 9 | 4.21875 | 2.953125 |
| Sacha, original | 8 | 3.5 | 5 |
| Ada, original | 4.5 | 4.5 | 4.5 |

Ada falls from second to third. Both versions use the same three multipliers for Sacha. The change decides which post gets each one. The example is checked in Rust and Lean. If the product objective is distinct authors in the first few slots, that deserves a separate metric before deployment.

## What was checked

| Question | Evidence |
|---|---|
| When does a cycle occur? Can a second player always win? | [Duels](ReplyParadox/Duels.lean) and [Connection](ReplyParadox/Connection.lean) prove the exact condition, the strategy, agreement with list scoring and absence of strict cycles of any length under the repair for fixed tie order. |
| Can an author lose more than a quarter? | [Bound](ReplyParadox/Bound.lean) proves retention and a tight example with exact rational arithmetic and individual factors in [¾, 1]. |
| Does the revised rule work for arbitrary author lists? | [Repair](ReplyParadox/Repair.lean) proves the maximum formula, monotonicity, ordering, stable ties, membership, decay and floor. |
| Does the counterexample survive extraction? | [AgainstAeneas](integrations/AgainstAeneas.lean) runs the existing extracted functions, including the three duels, crossover and hundred-rank jump. |
| What connects the proposal to Asher’s work? | [Generic](integrations/Generic.lean) reuses the actual extracted loops. It proves `runRepaired_spec`, `author_monotone`, `dominates_published`, `same_diversity` and `kept_floor` using his sorting, counts and score calculations. |
| What about the proposed Rust code? | [Regression](integrations/Regression.rs) builds X’s original and the patched files next to Asher’s Rust model. [Replay](integrations/Replay.lean) checks the repaired examples and produces the independent comparison data. |

**Trust boundary.** The exact proofs and general model results use Lean’s standard axioms only. The concrete binary64 checks use `native_decide`, which also trusts native compilation and floating-point execution. The generic result assumes Asher’s numeric laws, successful score fusion and bonus computations, no class factors, post-offset scoring, a batch within the 32-bit counter bound, multiplication by one as identity, nonnegative relevant scores and weights, and first and subsequent diversity multipliers equal to one and at most one respectively. The floor proof additionally assumes the stated floor and power bounds. These are explicit hypotheses, not a proof of every IEEE-754 operation.

The revised Lean program uses the extracted loops with a handwritten key traversal and call site. The proposed Rust diff was tested against it. We have no machine-checked equivalence theorem for the changed Rust source or its compiled binary. This work also inherits Asher’s documented Rust rewrites. A fresh extraction of the modified Rust would close part of that gap.

In the recorded run, all **31 Rust tests** passed, including a grid of 50,625 four-post batches. Both Rust versions matched the corresponding Lean output bits for **512 additional deterministic batches**, 70 of which distinguished the policies. This is coverage of synthetic inputs, with no estimate of production prevalence.

## Reproduce

Open [Reply-Paradox.html](Reply-Paradox.html) locally to play. No server, account, API key or package install is needed. With Node installed, `node scripts/demo.mjs` checks the HTML scoring function in six ordered duels and 732 slider, policy and order combinations.

The standalone proofs need only [elan](https://github.com/leanprover/elan) and Lean 4.34.0. From this directory run

```sh
./scripts/local.sh
```

The full replay also needs Git, tar, Rust 1.88 or compatible with edition 2024, and Asher’s Lean 4.36.0 project. If the exact checkout, upstream pin and LabelWindow build already exist at `~/x-formalize`, run

```sh
./scripts/verify.sh "$HOME/x-formalize"
```

For a new isolated checkout use

```sh
xf="$(mktemp -d)/x-formalize"
git clone https://github.com/AsherFeldman1/x-formalize.git "$xf"
git -C "$xf" checkout --detach ed4238b3299c82c44b2d837b2315d9337d9e3ce1
(cd "$xf" && sh scripts/fetch-upstream.sh)
(cd "$xf/aeneas/lean" && lake exe cache get && lake build ValueModel.LabelWindow)
./scripts/verify.sh "$xf"
```

The initial download includes Mathlib and may require several gigabytes. The verification script runs the local proofs, applies the patch to an isolated Git archive, runs the Rust suite, builds the additional Lean modules in scratch space, compares score bits and prints axiom dependencies. To run just the Rust suite with both source checkouts present, use `./scripts/upstream.sh "$xf"`. Upstream linter notices are included in [the recorded run](verification.txt).

### Sources

- [Asher Feldman, x-formalize at ed4238b](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1)
- [X, x-algorithm at 0045f53](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d)
- [Aeneas at 0a8562f](https://github.com/AeneasVerif/aeneas/tree/0a8562fa5bf989a4ecfd7d89af51f6b70509142b)

See [NOTICE](NOTICE) for attribution and [LICENSE](LICENSE) for the upstream Apache 2.0 terms.
