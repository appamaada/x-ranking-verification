# After scoring

**The first-slot swap can protect diversity in the score ranking for every reply discount, yet lose an author when a later filter picks one tweet per conversation.** Both statements hold for the same scoring rule.

[Two concrete replays](HARNESS.md) · [Rust trace](replay.txt) · [Lean audit](proof-log.txt) · [Proposed patch](patches/first-slot.patch) · [The README’s main example on X’s 24 December release](paradox.txt)

## The three tweets

You post an original worth 8. Ada replies to it, worth 7. You also post a reply worth 9 in another conversation. The reader follows both of you. The reply factor is 0.75. An author's second tweet keeps 0.625 of its points for diversity.

| Tweet | Published score | Swap score | Conversation |
|---|---:|---:|---|
| Your reply | 6.75 | 4.21875 | Separate thread |
| Your original | 5 | 8 | Your thread |
| Ada's reply | 5.25 | 5.25 | Your thread |

Before filtering, both rules put you and Ada in the first two places. [X's conversation filter](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/filters/dedup_conversation_filter.rs#L8-L49) keeps the highest-scoring candidate in each conversation. In your thread, Ada beats your 5 under the published rule, while your 8 beats her under the swap. Your reply in the other thread survives either way.

**The first two surviving tweets go from two authors to one.** The filter compares tweets across authors. A guarantee established within each author's group can be lost when the grouping changes.

The same filter can undo protection for an author's rank. Ada posts a 9, you post an 8 and Bob posts a 7. Your separate reply to Ada improves from 10 to 11. With the swap, your best score rises from 8 to 8.25. Ada's 9 beats your reply both times. Once the reply has taken your best slot, the original that survives is worth only 5. You fall from second to third.

[The Rust replay](replay.rs) ran 120 paired comparisons across eight scenarios, including every input permutation and fresh predictions. It runs the pinned scorer, selector and selected filters with local service stand-ins. Visibility passes, the carousel is off and optional rerankers do not intervene. These are counts of selected candidate authors. Conversation expansion may display ancestors, and further blending can change the screen. We haven't measured prevalence on live X.

## The exact scoring question

Take any finite batch, grouped by author. Starting scores are nonnegative. Every post has a fixed individual multiplier, such as 1 for an original or 0.75 for a reply. Its standalone score is starting score times individual multiplier.

For each author, start in stable descending order of starting score. The first diversity factor is 1. The second is d₁, the third d₂ and so on. Every factor lies in [0,1]. Final score is standalone score times diversity factor. The swap gives the first slot to the strongest standalone tweet only when it strictly improves on the first. The displaced tweet takes the winner's former slot. Other tweets keep their slots.

The question is whether, **for every batch and every k**, switching the rule on the same inputs can ever reduce the number of different authors in the first k scored tweets. Input positions are unique and resolve final-score ties. The proofs use exact rational numbers. The identities of the authors can change.

### Two distinct individual multipliers L and U

Assume 0 ≤ L < U. For any nonincreasing diversity schedule, the guarantee holds **if and only if every slot has a strictly positive multiplier**. There is no required comparison between the reply and second-tweet discounts. For example, replies can keep just 10% while a second tweet keeps 95%.

The reason is easiest to see in the base-score order. When there is a swap, a low-weight leader loses to a high-weight challenger. Any intervening tweet must be low-weight or it would already have beaten that challenger. It cannot outrank the old leader. Any later tweet had at most the challenger's starting score and at most its diversity factor. Thus no untouched tweet beat both exchanged tweets before the swap.

Even for schedules that can rise, [Zeros.binary_iff](ReplyParadox/Zeros.lean) gives an exact condition. Every slot must stay positive and, for every 1 ≤ j < i, either dᵢ ≤ dⱼ or U × dᵢ ≤ L. A rebound is harmless if it cannot lift a high-weight tweet past the low-weight leader. [TwoLevels.lean](ReplyParadox/TwoLevels.lean) proves both directions for positive schedules.

Why exclude zero? With d₁ = 0, take two tweets of equal starting score 1 by the same author, with factors 0.5 and 1, and put another author's zero-score tweet between them in the input. The first author gets a winning tweet and a zero under either rule. The swap changes which zero wins the input-order tie for second place. [Zeros.cannot_zero](ReplyParadox/Zeros.lean) generalizes this to any later zero slot. This necessity uses the stated domain allowing zero scores and ties.

### More individual weights

Assume strictly positive diversity factors, with a strictly decreasing sequence from the second slot onward. For any set of allowed nonnegative individual multipliers, [Sharp.sharp](ReplyParadox/Sharp.lean) gives an exact condition.

> For every allowed L, M and U with M < U, we need M × d₁ ≤ L.

For a finite set with at least two elements, multiply the second-highest allowed weight by the second-slot factor and compare it with the lowest allowed weight. With two weights this is automatic. When all weights in an interval [L,U] are allowed, [Sharp.interval](ReplyParadox/Sharp.lean) gives the boundary **U × d₁ ≤ L**, including equality. In the example configuration, 1 × 0.625 ≤ 0.75. The general set result and the two-level schedule result have different hypotheses.

A concrete failure uses three weights and d₁ = 0.9, d₂ = 0.81. All four starting scores are distinct.

| Author | Start | Weight | Published | Swap |
|---|---:|---:|---:|---:|
| You | 100 | 0.75 | 75 | 60.75 |
| You | 99 | 0.90 | 80.19 | 80.19 |
| You | 90 | 1 | 72.9 | 90 |
| Ada | 78 | 1 | 78 | 78 |

Ada is second before the swap and third afterwards. [Sharp.witness](ReplyParadox/Sharp.lean) constructs a four-tweet failure for every violation in its domain.

The exact model selects the first tied challenger in stable base-score order. The Rust patch uses input order among tied challengers. These coincide for the two-weight case. The multiple-weight theorem is stated for the precise Lean tie rule. No claim is made for class factors or arbitrary floating-point roundoff.

## Why no percentage change repairs the later filter

[Downstream.lean](ReplyParadox/Downstream.lean) checks two families of counterexamples for every reply multiplier w strictly between zero and one and every second-slot factor d from zero up to, but excluding, one. Original tweets have weight 1. The proof models a strict winner per conversation, with all candidates reaching that filter. The examples below use standalone scores. To produce a reply worth r on its own, give it starting score r / w.

- **Author count.** Start your original at 1. Choose a reply in a different thread with standalone score r strictly between max(w,d) and 1. Its starting score exceeds 1. Ada replies to your original with standalone score a strictly between d and r. Under the published rule, your original falls to d, so Ada survives with your other reply. Under the swap, the original keeps 1 and beats Ada. Both surviving tweets are yours.
- **Best surviving rank.** Give Ada's root 3, your separate tweet 1 and Bob's tweet (1+d)/2. Raise your reply to Ada from a standalone score between w and 1 to a standalone score of 2. Ada keeps the thread either way. Your separate tweet falls from 1 to d, passing below Bob. The proof computes the resulting ranks.

These are existence results in an exact model. They rule out a universal guarantee from tuning the two multipliers alone under this order of operations. The controlled Rust replay checks concrete cases of the same mechanism. It does not certify every binary input or every production path.

## What Feldman proved

[Asher Feldman's project](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1#ranking-aeneas) adapts the Rust source for Aeneas, including parameterizing arithmetic and rewriting iteration and sorting. His Lean theorem [compute_value_scores_spec](https://github.com/AsherFeldman1/x-formalize/blob/ed4238b3299c82c44b2d837b2315d9337d9e3ce1/aeneas/lean/ValueModel/Batch.lean) proves that the extracted default batch computation agrees with a list specification under its assumptions. His differential tests compare the adapted and published Rust implementations on sampled inputs. Neither those tests nor this project establish equivalence between a compiled Rust binary and an exact rational specification on all inputs.

## Reproduce

Run the following from the extracted directory.

```sh
./prove.sh
./replay.sh
```

The first command requires Lean 4.34.0 via elan, with no external Lean libraries. It compiles the entire proof chain and lists the dependencies of the key theorems. Only the standard axioms propext, Classical.choice and Quot.sound appeared in the [recorded run](proof-log.txt). The second requires Rust, Git and the pinned local source repositories. See [the reproduction notes](HARNESS.md) for the paths and the boundaries of the replay.

The proof modules [General](ReplyParadox/General.lean) and [TopK](ReplyParadox/TopK.lean) connect individual rankings to the number of authors. At a fixed score cutoff, retaining every represented author and gaining no repeat appearances suffices. Two size-k rankings can have different cutoffs. If the new cutoff is easier, every old author still qualifies. If it gets harder, the count of extra appearances can only fall. In either case, k seats contain at least as many different authors.

See [NOTICE](NOTICE) and [LICENSE](LICENSE) for source credits.
