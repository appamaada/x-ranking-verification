# The Reply Paradox

> This earlier experiment uses full reordering. See [First Slot](README.md) for the later swap, its proof and the current tests.

**Can making one post more appealing push its author from first place to 101st?** Yes, in the published X scorer. We reproduced the drop by increasing one predicted probability by a single representable step. A change to the order in which the scorer assigns diversity discounts prevents this reversal under the assumptions below.

[Open the offline game](First-Slot.html) · [Read the patch](patches/score-order.patch) · [View the original test run](original-verification.txt)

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
