# The reply paradox

*By [Sacha](https://github.com/appamaada) and OpenAI Codex*

## TL;DR

**We’ve proved in Lean that X can preserve author diversity (a [stated objective](https://committees.parliament.uk/publications/52491/documents/291727/default/#page=19)) and still guarantee that improving a reply never lowers your best tweet score.**

We take X’s main objective to be maximizing what it calls [“unregretted user minutes”](https://transparency.x.com/assets/dsa/dsa-sra/dsa-sra-2023/TIUC-DSA-SRA-Report-2023.pdf#page=65), the time you’re glad you spent on X. For You aims to show [recent, relevant tweets](https://help.x.com/en/resources/recommender-systems/for-you-home-timeline-recommendations), balance familiar accounts with new discoveries and give readers enough context to understand replies.

X also penalizes repeated appearances by the same author to keep the feed varied. But the way it applies this penalty means that **raising the starting score of one reply can cut your best final score across all your tweets by as much as 25%.**

We proved that 25% is the exact worst-case loss. We then devised a change that eliminates it. X already [counts distinct authors](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/response_diversity_stats_side_effect.rs#L204-L305) near the top of the feed. We proved that our rule includes at least as many distinct authors as X’s at **every** cutoff.

Both results hold for every input covered by [our model of X’s published Rust scorer](#what-formal-verification-established). Later filters can undo the guarantees.

## One spot, three tweets

A reader follows you and Ada. There’s room for one tweet. Your original starts at 8 points, your reply at 7.875 and Ada’s original at 7. Your original wins.

Now your reply improves to 8. It comes first in the input, so it wins the tie. X [decides which tweet escapes the repetition penalty](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/xai-value-model/scoring.rs#L313-L345) **before** applying the reply penalty.

| Tweet | New starting score | X’s final score | Our final score |
|---|---:|---:|---:|
| Your original | 8 | 5 | **8** |
| Your reply | 8 | 6 | 3.75 |
| Ada’s original | 7 | **7** | 7 |

Your original keeps 62.5% of its points. Your reply escapes that penalty but still loses 25% for being a reply. Your best score falls from 8 to 6.

**Ada wins with the same 7.** A penalty for repetition decides what the reader sees, even though there’s no room for a repeat.

## Why exactly 25%?

None of your tweets can finish above your highest starting score. Raise any one of those starting scores and the new leader starts at least as high as the old one. It escapes the repetition penalty and keeps at least 75% of its points.

So your best final score must retain at least 75% of its previous value. [Lean checked that bound](Reply-Paradox/ReplyParadox/Bound.lean#L43-L75). The fall from 8 to 6 shows it’s exact.

## We kept both penalties

We first assigned repetition penalties in order of what each tweet would score on its own. That protected your best score, but [it could push another author out of the top two](Reply-Paradox/README.md#what-diversity-means-here).

[Our fix](First-Slot/README.md) changes at most two scores per author. We compare your tweets after individual penalties, before any repetition penalty. If the strongest outscores the tweet currently exempt, the two swap repetition penalties. Ties change nothing.

- **Your best score can’t fall when you improve a tweet.** It [always equals your highest standalone score](First-Slot/ReplyParadox/Swap.lean#L175-L220). With the tweets and weights fixed, raising a starting score can’t lower that maximum.
- **The author count can’t fall when we switch rules.** Give both rules the same tweets. At every cutoff, from the first tweet to the whole list, our ranking includes [at least as many distinct authors](First-Slot/ReplyParadox/TopK.lean#L241-L254).

## What formal verification established

[Asher Feldman](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) used Aeneas to translate an adapted version of X’s Rust scorer into Lean. We [reproduced the reversal](First-Slot/integrations/AgainstAeneas.lean#L48-L63) with his scoring routines and [implemented the swap](First-Slot/integrations/Swap.lean) alongside them.

For the proofs, we wrote an [exact mathematical model](First-Slot/ReplyParadox/Repair.lean#L1-L70) of that scoring step using [X’s published defaults](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/vm-ranker/params.rs#L217-L264). Starting scores are nonnegative, individual multipliers range from 0.75 to 1, and input order resolves ties. X’s live settings can vary.

Lean checked each step of our proofs. As a cross-check, [Rust and Lean agreed bit for bit on 512 batches](First-Slot/verification.txt#L190). We haven’t proved that the compiled Rust matches our model on every input.

## Would X want this change?

We [reviewed X’s public statements, code and experiments](Relative-Drop/X-Ranking-Evidence.md) to follow its objectives as closely as possible. We found no public formula for how X weighs them.

In its [10 April 2025 response to the UK House of Commons, page 19](https://committees.parliament.uk/publications/52491/documents/291727/default/#page=19), X stated its goal explicitly.

> Author Diversity: Avoid too many consecutive posts from a single author.

**The goal is X’s. The guarantee at every cutoff is ours.** Counting authors captures only part of that goal. Compare **A B B A** with **A B A B**. Both lists have the same author count at every cutoff. Only the first puts two tweets by B together.

Even the author count can fall after scoring. X [keeps one winner per conversation](After-Scoring/README.md). If the swap lets your original beat Ada’s reply in one thread and you already win another, a page with two authors now has one.

We tried [selecting authors and threads together](Thread-Choice/README.md) and found [a genuine trade-off](Relevance/README.md). Maximizing total relevance can replace your 10-point tweet with your 4-point tweet precisely because the latter improved from 1 to 4.

We tested [six criteria of our own](Six-Measures/README.md) covering relevance, author count, concentration, spacing, first appearances and each author’s best displayed tweet. A tie let us improve all six while preserving X’s adjusted score at every rank. Our strictest rule rejected another proposal that improved all six but cost 3.875 points by X’s scoring rule.

## How much repetition could we remove from a real feed?

Sacha’s For You feed had **zero** consecutive repeats. Yet positions 34–36 read **A, B, A**.

We [kept all 105 tweets](Rolling-Windows/README.md) in an offline copy, fixed every author’s first position and preserved the order of their tweets. In each of the 5,565 possible stretches, or **windows**, we required at least as many authors, no larger share for the most frequent author and no increase in concentration (the sum of squared author shares).

**For this feed, we proved the exact trade-off between spacing and movement in Lean.**

| Maximum move per tweet | Windows gaining authors | Fewest tweets between repeats |
|---|---:|---:|
| 0–5 places | 0 | 1 |
| 6–9 | 120 | 1 |
| **10–42** | **656** | **11** |
| 43 or more | 920 | 19 |

Moving five tweets at most ten places each gave us [12 different authors in every stretch of 12](Rolling-Windows/Spacing.lean). No ordering under that limit could guarantee 13. To improve even one more window, [a tweet had to move at least 43 places](Rolling-Windows/Main.lean#L66-L86).

We [replayed 1,325 historical feeds](Feed-Study/README.md) from 2023 under the ten-place limit. We widened the shortest gap in 529 feeds. The search ruled out a gain in 663 and left 133 unresolved.

**Would readers prefer it?** We don’t know. Someone stopping at position 40 would miss a tweet we moved from 36 to 46. We couldn’t see X’s scores. [Our proposed test for X](Feed-Pilot/X-request.md) would measure how often improvements survive the filters and what they cost in X’s own scores.

## Reproduce the results

After cloning, open [the three-tweet demo](First-Slot/First-Slot.html) or [the feed experiment](Rolling-Windows/Rolling-Windows.html) locally.

With elan, Lean 4.34.0 and Python 3.9+ installed, run the scoring proofs and the [independent feed replay](Rolling-Windows/replay.py).

```sh
sh First-Slot/scripts/local.sh
sh Rolling-Windows/verify.sh
```

For all ten Lean chapters, run `sh verify.sh` with a Rust compiler supporting edition 2024 and a native linker. Node.js enables eight demo checks.

<details>
<summary>Further proofs and optional replays</summary>

[Compatible upgrades](Greatest-Upgrade/README.md) · [Displayed repeats](Diminishing-Returns/README.md) · [Losses relative to X](Relative-Drop/README.md) · [General solver](Rolling-Windows/Arbitrary.lean) · [Six-tweet counterexample](Rolling-Windows/Counterexample.lean)

Follow [First Slot’s setup instructions](First-Slot/README.md#reproduce) and export `X_FORMALIZE` as the absolute path of the prepared checkout. Fetch the second X revision while keeping the first checked out.

```sh
git -C "$X_FORMALIZE/vendor/x-algorithm" fetch origin 303c941ad2758d42e51c1224782d25782e9dcdb6
sh verify.sh
```

For the [historical pilot](Feed-Pilot/README.md), export `FEED_ARCHIVE` as the path to the [original Figshare ZIP](https://ndownloader.figshare.com/files/59841197) and `PILOT_PYTHON` as the path to a Python interpreter with pandas 2.2.3. Run `sh verify.sh` again. The [100-post study](Feed-Study/README.md) runs separately.

```sh
"$PILOT_PYTHON" -B Feed-Study/study.py "$FEED_ARCHIVE" --historical
```

</details>
