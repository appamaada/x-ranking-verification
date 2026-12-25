# The reply paradox

*By [Sacha](https://github.com/appamaada) and OpenAI Codex*

## TL;DR

We used X’s published code to score 102 candidate tweets for one reader’s For You feed. **Rank is a tweet’s position when we sort those candidates from highest to lowest score.** Later filters can change what the reader actually sees.

In our test, your original tweet ranked first and a reply you wrote ranked last. We slightly increased the predicted chance that the reader would respond to your reply. That shifted X’s repeat-author penalty from your reply to your original tweet.

**Your reply rose to 101st. Your original tweet fell to 102nd.** All 100 other tweets now outranked both of yours.

We proved in Lean that our revised scoring rule protects your best score without reducing the number of distinct authors at any cutoff. Both guarantees apply before filtering.

We tried to stay as close as possible to X’s stated goals of showing [recent, relevant posts](https://help.x.com/en/resources/recommender-systems/for-you-home-timeline-recommendations) and [avoiding too many consecutive posts by one author](https://committees.parliament.uk/publications/52491/documents/291727/default/#page=19). Our [review of X’s statements, code and experiments](Relative-Drop/X-Ranking-Evidence.md) found no public rule for how X weighs those goals.

## Why the reply wins and the author loses

In the [scorer we tested](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/xai-value-model/scoring.rs#L376-L406), X exempts your top tweet from the repeat-author penalty **before** penalizing replies. In this example, your second-ranked tweet keeps 62.5% of its points. Replies keep 75%. Both penalties can apply.

| Tweet | Starting score | Before | After | After our fix |
|---|---:|---:|---:|---:|
| Your original | 8 | **8** | 5 | **8** |
| Your reply | 7.9 → 8.1 | 3.703125 | 6.075 | 3.796875 |
| Each of 100 other authors’ tweets | 7 | 7 | **7** | 7 |

Your reply takes the exemption from your original, then loses a quarter of its own points. All 100 rivals pass you. In the [Rust test](First-Slot/verification.txt#L81-L86), the smallest representable increase in the predicted chance of someone replying to your reply caused the same drop.

Our first fix ranked all your tweets by what they’d score on their own. [That could push another author out of the top two](Reply-Paradox/README.md#what-diversity-means-here). [Our revised rule](First-Slot/README.md) keeps both penalties. It swaps the repetition penalties of just two tweets, and only if your strongest tweet on its own outscores the one currently exempt.

## What formal verification established

We built on [Asher Feldman’s work](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1), which used Aeneas to translate an adapted Rust scorer into Lean. We [reproduced the reversal](First-Slot/integrations/AgainstAeneas.lean#L80) with those routines and [modeled the fix](First-Slot/integrations/Swap.lean) alongside them.

Lean checked our proofs that two guarantees hold for every input satisfying our model’s assumptions.

1. **When a tweet improves.** Under our rule, raising one or more of your starting scores [cannot lower your best final score](First-Slot/ReplyParadox/Swap.lean#L205). This assumes nonnegative scores and weights, with the tweets and weights fixed.
2. **When the rule changes.** For the same input, our rule shows [at least as many distinct authors](First-Slot/ReplyParadox/TopK.lean#L251) as X’s in the first *k* places, for every *k*, under the modeled discounts and tie rules.

These guarantees stop at scoring. The [conversation filter](After-Scoring/README.md) keeps one tweet per thread. If your original now beats Ada’s reply in one thread and you also win another, two authors become one.

Rust and Lean [agreed bit for bit on 512 batches](First-Slot/verification.txt#L190). Equivalence to compiled Rust on all inputs remains unproved. We don’t know how often readers see the reversal.

## Would X count this as an improvement?

Even [selecting authors and threads together](Thread-Choice/README.md) created trade-offs. [Maximizing total relevance](Relevance/README.md) could replace your 10-point tweet with your 4-point tweet when the latter improved from 1 to 4.

We compared alternative selections on [six criteria](Six-Measures/README.md) of our own, covering relevance, author count, concentration, spacing, first appearances and each author’s best displayed score. **Our strictest rule also preserves X’s adjusted score at every rank.** It rejected a proposal that improved all six because X’s adjusted total fell by 3.875 points. With tied scores, we found an improvement that passed every check.

## What we could test on a real feed

We tested an offline copy of Sacha’s 105-tweet For You feed. We couldn’t see X’s scores or rejected tweets, so we kept every tweet X selected and changed only the order.

In [246 of 1,338 historical snapshots](Feed-Pilot/README.md) from 2023, a single swap reduced adjacent repeats among the first 35 tweets. Sacha’s feed had **zero** adjacent repeats. Yet positions 34–36 read **A, B, A**.

We compared all 5,565 contiguous stretches of Sacha’s feed, or **windows**, before and after reordering using [three measures X records](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/response_diversity_stats_side_effect.rs#L226-L255). In each window we required at least as many distinct authors, no larger share for the most frequent author, and no increase in concentration (the sum of squared author shares).

Testing **every** window was our choice. We fixed each author’s first position and kept their tweets in order.

| Maximum move per tweet | Windows gaining authors | Fewest tweets between repeats |
|---|---:|---:|
| 0–5 places | 0 | 1 |
| 6–9 | 120 | 1 |
| **10–42** | **656** | **11** |
| 43 or more | 920 | 19 |

By moving five tweets at most ten places each, [we eliminated repeats in every stretch of 12](Rolling-Windows/Spacing.lean). Every ordering allowed at that limit still has a repeat in some stretch of 13. Improving a 657th window requires [a move of at least 43 places](Rolling-Windows/README.md).

With 100 authors, only five tweets could move. Lean [proved the search complete](Rolling-Windows/Reduction.lean). At each limit, [one ordering matched or beat every alternative](Rolling-Windows/Main.lean#L16) on all three measures in every window. [A six-tweet counterexample](Rolling-Windows/Counterexample.lean) shows why other feeds can require trade-offs.

**Would readers prefer it?** We don’t know. Someone stopping at rank 40 would miss the tweet we moved from 36 to 46. [Testing the relevance cost](Feed-Pilot/X-request.md) would require X’s candidate pools, scores and downstream filters.

## Reproduce the results

Open [the interactive experiment](Rolling-Windows/Rolling-Windows.html) locally after cloning. With elan, Lean 4.34.0 and Python 3.9+ installed, run the final proofs and [independent replay](Rolling-Windows/replay.py).

```sh
sh Rolling-Windows/verify.sh
```

For all ten Lean chapters, run `sh verify.sh` with a Rust compiler supporting edition 2024 and a native linker. Node.js enables the eight demo checks.

<details>
<summary>Further proofs and optional replays</summary>

[Compatible upgrades](Greatest-Upgrade/README.md) · [Displayed repeats](Diminishing-Returns/README.md) · [Losses relative to X](Relative-Drop/README.md) · [General solver](Rolling-Windows/Arbitrary.lean)

Follow [First Slot’s setup instructions](First-Slot/README.md#reproduce) and export `X_FORMALIZE` as the absolute path of the prepared checkout. Fetch the second X revision while keeping the first checked out.

```sh
git -C "$X_FORMALIZE/vendor/x-algorithm" fetch origin 303c941ad2758d42e51c1224782d25782e9dcdb6
sh verify.sh
```

For the historical replay, set `FEED_ARCHIVE` to the [original Figshare ZIP](https://ndownloader.figshare.com/files/59841197) and `PILOT_PYTHON` to a Python interpreter with pandas before running the root script.

</details>
