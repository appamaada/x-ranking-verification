# Verifying the Rust change in PR #310

[The proposal](https://github.com/xai-org/x-algorithm/pull/310) is off by default. The [patch](exempt-best-post.patch) is the diff from [X’s 24 December source](https://github.com/xai-org/x-algorithm/tree/303c941ad2758d42e51c1224782d25782e9dcdb6) to [the corrected Rust code](https://github.com/appamaada/x-algorithm/blob/e5b1027f58a069ad0dc7c5da68cd9fc80f71dc57/xai-value-model/scoring.rs#L491-L584).

**Lean checks the two Rust functions that decide and calculate the final score change.** We extracted them with Charon and Aeneas from the patched scoring file. The ranking proof uses their actual translated return values. The code that chooses the pair, calculates the inputs and writes the outputs back into the batch is tested separately.

## Why the first version failed

The [prototype](../First-Slot/patches/first-slot.patch) simply swapped repetition multipliers. Its proofs used exact arithmetic. Two inputs show why a machine implementation needs more care.

| Input in tie-breaking order | X | Prototype | Corrected PR |
|---|---|---|---|
| A reply 1.2, B original 0.5625, A original 0.9 | A B A | A A B | A B A |
| A reply 0.19, A original 0.14250000000000004 | 0.23156250000000006 | 0.23156250000000003 | 0.23156250000000006 |

The first row gives author order. The second gives the two scores added in Rust. In each case the reader follows both accounts or the single author. In the first row, 1.2 × 0.75 rounds just below 0.9. Both secondary scores round to 0.5625. Stable ordering lets the reply take B’s seat. Add 48 higher-scoring authors and the same issue [costs one author at the top-50 cutoff](../After-Scoring/paradox.txt). In the second row, the reply loses slightly more than the original gains.

## What changed

We compute the published scores first. For each author, we track the exempt post, the best standalone post and the actual highest final score, retaining input order on ties. A candidate for promotion must beat the exempt post on standalone score. If a third post already leads, we leave the scores alone. A challenger already leading can keep the lead, which matters on topic feeds.

The two Rust functions use unsigned bit patterns of finite nonnegative scores. In this range the bit patterns follow numerical order.

- [rescore_pair](Lean/Rounding.lean) accepts a strictly higher target and a positive secondary score no greater than the old leader. It checks the encodings and returns the original pair when these conditions fail.
- [guarded_score](Lean/GuardProof.lean) makes the secondary score fall strictly, preventing a rounded tie from moving an earlier repeat ahead of another author. It also limits the drop to a number of representable steps the leader’s gain can cover. Spacing changes at powers of two. The guard credits higher steps and allows cheaper lower steps across those boundaries. A proposed score that already fits both checks is kept.

The corrected values need not equal a literal swap of multipliers. This is a conservative correction. We do not claim that it makes the smallest possible adjustment.

## What Lean checked

| Result | Scope |
|---|---|
| [Pair computation](Lean/PairProof.lean) | For every four 64-bit inputs and either assignment, the extracted code returns normally. It either keeps the pair unchanged or satisfies the score bounds. Every eligible call reaches the requested high score. |
| [Binary64 arithmetic](../First-Slot/ReplyParadox/Binary64.lean) | The bounds cover normal and subnormal scores. We express every finite score with a zero sign bit in units of 2⁻¹⁰⁷⁴ and prove that the exact gain covers the exact loss. |
| [Ranking](Lean/Bridge.lean) | Given one such update or no change per author, unique input positions, the correct previous leader, and no other score changes, switching rules cannot lower any author’s best score, the distinct-author count at any cutoff or the exact sum of the rounded scores at any cutoff. Each rule uses its own scores. |
| [Increasing a score](Lean/Bridge.lean) | Comparing two different inputs additionally requires that the highest rounded standalone score does not fall and that on each input the caller either keeps an already optimal result or supplies that maximum to an eligible update. These hypotheses are explicit in `Targeted` and `extracted_upgrade`. |

A sum here is the mathematical sum of the values stored in the score array. A later floating-point accumulator may introduce its own rounding. We have no proof of the hash-map scan, the construction of the standalone and proposed scores, the array writes, compiler output, or X’s later ranking stages. The public source lacks the full configuration service for building `vm-ranker`. The branch for `multiplier_pre_offset` is unchanged.

**A limit worth knowing.** If the old secondary score is zero, a strict reduction is impossible and the guard skips the update. For example, with the topic weight 0.5 and the smallest positive subnormal t, give one followed author two replies and an original in that order. Increasing their starting scores from (0, t, t) to (t, t, t) can still lower the best from t to zero through underflow. The conditional upgrade theorem excludes this case. The universal 25% statement in the main README belongs to the exact main-feed model.

## Reproduce

From the repository root, with Git, tar and Rust supporting edition 2024, run the Rust tests and [synthetic comparisons](results.txt).

```sh
git clone https://github.com/xai-org/x-algorithm
git -C x-algorithm fetch origin 303c941ad2758d42e51c1224782d25782e9dcdb6
sh Pull-Request/check.sh x-algorithm
sh After-Scoring/paradox.sh x-algorithm
```

The test uses stand-ins for the hash map and an unused hashing dependency. It checks 13 Rust tests, both counterexamples and 102,348 one-step promotions with tied scores. The earlier two-million-upgrade tests use multiples of 1/256, so those tests alone missed the bug. On that grid, the main-feed defaults gave 38,054 best-score drops with the published rule and zero with the change. All 12,002,696 tested cutoffs passed. The switch-off run compares non-NaN score bits and treats all NaNs as equal. Across a separate two million varied settings and inputs, 19,132 batches differed from the prototype. Those runs include configurations outside the model. None of these counts estimates frequency on X.

For Lean, [prepare Feldman’s pinned checkout](../First-Slot/README.md#reproduce) and set `X_FORMALIZE` to its absolute path. Replay the checked-in extraction with Lean 4.36.0 and its pinned Aeneas library.

```sh
sh Pull-Request/verify-lean.sh "$X_FORMALIZE"
```

For a fresh extraction, install the matching [Charon and Aeneas release](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.08-0a8562f) on PATH, including the bundled driver and libraries. Then run

```sh
rustup toolchain install nightly-2026-11-25 --profile minimal
git -C "$X_FORMALIZE/vendor/x-algorithm" fetch origin 303c941ad2758d42e51c1224782d25782e9dcdb6
REEXTRACT=1 sh Pull-Request/verify-lean.sh "$X_FORMALIZE"
```

The script applies the patch to an isolated Git archive. It includes the complete scoring file in a temporary crate, translates the call tree rooted at `rescore_pair`, requires a byte-for-byte match with [Rounding.lean](Lean/Rounding.lean) and checks the proofs. The two dependency stand-ins are outside that call tree. [The audited theorems](Lean/Audit.lean) use only [Lean’s standard axioms](Lean/audit.txt). We rely on Rust’s translation into Lean and the binary64 bit representation.
