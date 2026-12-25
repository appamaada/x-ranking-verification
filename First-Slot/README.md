# First Slot

**Your reply gets better. Both your tweets lose.**

[Try the three tweets](First-Slot.html) · [See the original prototype](patches/first-slot.patch) · [Read the Lean proof about author counts](ReplyParadox/TopK.lean) · [Check the run log](verification.txt)

This chapter preserves the original exact rule and the prototype tested against Feldman’s scorer. Rounding can violate the prototype’s guarantees. [The current Rust proposal and its extracted Lean proof](../Pull-Request/README.md) address the two counterexamples.

## The original problem

One reader follows you and Ada. You’ve tweeted “I’ve proved the algorithm is fair.” X’s published scoring code, with the settings used here, gives your two tweets different treatment. Only one escapes a penalty for showing the same author twice. Replies separately lose a quarter of their points. The order of those decisions matters.

| Tweet | Starting points | Final points before | Final points after |
|---|---:|---:|---:|
| Your original | 8 | **8** | 5 |
| Your reply, “You’re overlooking a small detail.” | 7.9 → 8.1 | 3.703125 | 6.075 |
| Ada, “Have you tried logging off?” | 7 | 7 | **7** |

Your reply edges ahead of your original. The scorer now discounts the original to 5. Only then does the reply lose a quarter of its own points. **Ada wins with the same 7.** If 100 different authors each had one tweet worth 7, your best tweet would fall from first to 101st.

We reproduced that fall in X’s Rust code and Asher Feldman’s extracted scorer. In one run we changed just one prediction, the probability of the reader replying to your reply. We also tested neighboring binary64 values at 8%. [The original experiment](Original.md) explains the numbers and the three-way cycle when tweets compete in pairs. All examples are synthetic. We measure the score before any later filtering or reranking. We don’t know X’s production settings, intent or the frequency of these cases.

## Two possible changes

A tweet’s **standalone score** is what it earns without a same-author discount, holding the earlier inputs fixed. In the example, an original keeps its starting points and a reply keeps 75%.

| Rule | How it assigns the same-author discounts |
|---|---|
| Published | Order each author’s tweets by starting points. |
| Full reorder | Order all of that author’s tweets by standalone score. |
| First-slot swap | Start with the published order. If the best standalone tweet strictly beats the current leader on standalone score, exchange just those two discounts. |

Why bother with a smaller change? Give one author an original worth 10, a reply worth 9 and another original worth 8. Give Ada one tweet worth 4.5. Full reordering raises the 8’s final score from 3.5 to 5, pushing Ada out of the first two places. The swap leaves the leading 10 alone. Ada keeps second place.

### Proofs in the exact model

- [Swap.lean](ReplyParadox/Swap.lean) proves that the author’s highest final score equals their highest standalone score. Increasing starting scores with the same nonnegative individual weights cannot lower that maximum. It also proves that the multiplier sequence and candidate membership are preserved, and rules out cycles of strict two-tweet wins with fixed input order.
- [TopK.lean](ReplyParadox/TopK.lean) proves that, **on the same batch, at every cutoff k**, the swap shows at least as many different authors as the published rule. The proof permits ties, arbitrary finite group sizes and any choice among strictly better challengers. It counts authors, so their identities may change. It makes no promise about the ranking of every individual tweet.
- [Total.lean](ReplyParadox/Total.lean) proves that, on the same batch, the k highest final scores under the swap add up to at least as much as under the published rule, for every k. It needs only nonnegative scores.
- [Bound.lean](ReplyParadox/Bound.lean) proves that the original rule can lose up to a quarter of the author’s best score, and the bound is tight.

For the author-count theorem, group tweets by author, use unique input positions to resolve final ties, nonnegative starting points, fixed individual factors between ¾ and 1, and the published example schedule ¼ + ¾ × ½ᵏ for position k starting at zero. These proofs use exact rational numbers. The executable exact model breaks ties among challengers in stable base-score order. The patch and replay use input order. With individual factors ¾ and 1, challengers that strictly beat the original leader must have factor 1, so a tie among them is also a base-score tie. The general theorem `top_k_for` allows either choice.

**Why the count holds.** At any fixed score threshold the old leader was already ahead of all later tweets whenever a swap occurs. The new leader gets stronger, and the only other affected position gets weaker. So no author loses their only qualifying tweet, and nobody gains an extra qualifying tweet beyond their first. To fill k places, the threshold might move. If it gets easier, all previously represented authors still qualify. If it gets harder, the number of repeat appearances cannot increase. Either way at least as many authors fit.

### Implementation and evidence

[The Rust patch](patches/first-slot.patch) applies to the clean X revision below, independently of [full reordering](patches/score-order.patch). It adds a linear pass and temporary storage for keys and per-author leaders, and exchanges only the two diversity factors. Disabled diversity and the pre-offset path are unchanged. The patch keeps the published allocation if a starting score or standalone key is nonfinite. It uses class-adjusted scores when active. These branches have Rust tests.

[The Aeneas integration](integrations/Swap.lean) composes Feldman’s extracted loops with a handwritten traversal and exchange. Lean checks the composition against its specification and verifies that the exchange stays within each author, preserves network factors and transfers the first diversity factor to a maximizer. The refinement assumes the upstream numeric laws, successful fusion and bonuses, multiplication by one as identity, a batch within the 32-bit counter bound, post-offset scoring and no class factors. See `runSwap_spec` for the precise hypotheses.

The exact proofs and general integration proofs use only standard Lean axioms. The concrete float examples use native compilation. We tested the Rust patch against the Lean composition. The [revised PR](../Pull-Request/README.md) has a fresh extraction of its score update. A proof connecting the entire floating-point implementation to the exact model remains open.

| Check | Result |
|---|---|
| Rust suite | 44 passed |
| 150,000 four-tweet batches, all 15 ways to group authors, every cutoff | Swap improved at least one cutoff in 1,772 batches and reduced none. Full reordering reduced at least one cutoff in 140. |
| 50,625 four-tweet batches with one author | Same maximum as full reordering, at most two changed final scores per batch |
| 512 additional deterministic batches | Rust and Lean matched bit for bit across all three rules and 9,156 scores. The swap changed 48 batches relative to the published scorer. |
| Offline demo | Six ordered duels, 1,098 three-post configurations, three four-post comparisons and five tie or swap cases passed in Node. Browser rendering was not tested. |

These are designed test cases. The counts tell us nothing about prevalence on X.

## Reproduce

Open [First-Slot.html](First-Slot.html) locally to play. No server, account, API key or package install is needed. With Node installed, `node scripts/demo.mjs` checks the HTML scoring function in six ordered duels and 1,098 slider, policy and order combinations.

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

The initial download includes Mathlib and may require several gigabytes. The verification script runs the local proofs, applies each patch to a separate Git archive, runs the Rust suite, builds the additional Lean modules in scratch space, compares score bits and prints axiom dependencies. To run just the Rust suite with both source checkouts present, use `./scripts/upstream.sh "$xf"`. Upstream linter notices are included in [the recorded run](verification.txt).

### Sources

- [Asher Feldman, x-formalize at ed4238b](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1)
- [X, x-algorithm at 0045f53](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d)
- [Aeneas at 0a8562f](https://github.com/AeneasVerif/aeneas/tree/0a8562fa5bf989a4ecfd7d89af51f6b70509142b)

See [NOTICE](NOTICE) for attribution and [LICENSE](LICENSE) for the upstream Apache 2.0 terms.
