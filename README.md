# On X, a great repost or reply can get your original tweet penalized

*By [Sacha](https://github.com/appamaada) and OpenAI Codex. [Reviewed by Opus 5.6](#ai-review).*

## TL;DR

**The problem.** Reposting something great, or replying with something great, can cause an original tweet of yours to be penalized.

X lets only your top tweet keep its full score and marks down the rest. When a repost or reply takes the top spot, your original gets marked down. X then marks down the repost or reply too, for not being an original. A consequence of this is that **you can end up with two lower scores instead of one high one.** In X’s current algorithm, this behaviour [first appears in the 13 August 2026 release](#the-august-change-that-caused-it).

**How we found it.** Each tweet has a starting score, X’s estimate of its appeal to one reader, and a final score after these penalties. Building on [Asher Feldman’s Lean formalization](https://asherfeldman.com/blog/x-algorithm/) of X’s algorithm, we asked whether raising one tweet’s starting score could ever lower the highest final score among all its author’s tweets. We discovered that the order in which X applies its penalties makes precisely that possible. We found it by reasoning about how the two penalties interact, [reproduced it in Rust](Reply-Paradox/README.md#reproducing-it-from-probabilities), and then used Lean to prove it, establish the [exact worst-case loss of 25%](#why-exactly-25), and verify our proposed fix under [the model’s assumptions](#what-formal-verification-established).

**In X’s published scorer, posting a reply or repost can cut the highest final score among all your tweets by 25% for a reader who follows you.** This can happen when the new tweet’s starting score is level with your best original’s, or less than a third ahead. It can also happen with a reply or repost you’ve already posted, if X raises its starting score. 25% is [the exact worst case](#why-exactly-25) in our model of the main For You scoring step.

**The fix.** We’ve proved in Lean, for [an exact model](#what-formal-verification-established) of X’s scoring step, that X can show at least as many different authors as it does now and still guarantee that neither posting another tweet nor raising one tweet’s starting score ever lowers the highest final score among all your tweets. We [proposed it to X](https://github.com/xai-org/x-algorithm/pull/310) on 25 December 2026.

**The first Rust version broke two guarantees through rounding.** We fixed both failures and [used Lean to verify the two Rust functions that update the scores](Pull-Request/README.md).

We take X’s main objective to be maximizing what it calls [“unregretted user minutes”](https://transparency.x.com/assets/dsa/dsa-sra/dsa-sra-2023/TIUC-DSA-SRA-Report-2023.pdf#page=65), the time you’re glad you spent on X. For You aims to show [recent, relevant tweets](https://help.x.com/en/resources/recommender-systems/for-you-home-timeline-recommendations), balance familiar accounts with new discoveries and give readers enough context to understand replies.

X already [counts distinct authors](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/response_diversity_stats_side_effect.rs#L204-L305) near the top of the feed. Its [stated diversity goal](https://committees.parliament.uk/publications/52491/documents/291727/default/#page=19) is to avoid too many consecutive tweets from one author. Our rule usually helps there too. On random feeds, it [reduced back-to-back tweets two to nine times as often as it increased them](#would-x-want-this-change).

## One spot, three tweets

A tweet’s [starting score](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L529-L568) is its score for one reader just before these two penalties. X uses predictions such as likes, replies and time spent. It can reuse a cached score and apply earlier adjustments. Whenever we raise one starting score, everything else stays the same. Writing a better reply may raise it, but that’s up to X’s model.

A reader follows you and Ada. There’s room for one tweet. Your original starts at 8 points, your reply at 7.875 and Ada’s original at 7. Your original wins.

Now your reply’s starting score rises to 8. It comes first in the input, so it wins the tie. X [decides which tweet escapes the repetition penalty](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L393-L425) **before** applying the reply penalty.

| Tweet | New starting score | X’s final score | Our final score |
|---|---:|---:|---:|
| Your original | 8 | 5 | **8** |
| Your reply | 8 | 6 | 3.75 |
| Ada’s original | 7 | **7** | 7 |

Your original keeps 62.5% of its points. Your reply escapes that penalty but still loses 25% for being a reply. Your best score falls from 8 to 6.

**Ada wins with the same 7.** A penalty for repetition decides what the reader sees, even though there’s no room for a repeat.

## Reposts have the same problem

X [takes the same 25% off reposts](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L416-L425). Make your reply a repost in the example above and no number changes. Your best score still falls from 8 to 6, and our fix still keeps it at 8.

Reposts add a twist. X [counts a repost as your tweet](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/candidate_hydrators/core_data_candidate_hydrator.rs#L173-L175) but [scores it with its predictions for the tweet you shared](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/scorers/phoenix_scorer.rs#L184-L189). If X’s prediction for that tweet rises, your repost can take the exemption and leave your original with the repetition penalty. **A higher score for someone else’s tweet can pull your best score down.**

The 25% bound, our fix and its proofs cover any mix of originals, replies and reposts.

## The reversal survives the steps we tested

After scoring, X [pushes near-duplicate and very similar tweets to the bottom](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/scoring/mod.rs#L100-L105), sorts by score, keeps the top 50, filters them and mixes in ads. [None of these steps](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/README.md?plain=1#L141-L175) recalculates the repetition penalty with X’s default settings. We ran the example above through [X’s scorer, selector and four filters](After-Scoring/paradox.txt) with the updated PR switched off and on.

| Starting score raised from 7.875 to 8 | Your original under X’s rule | Your original with our fix |
|---|---|---|
| A reply in another thread | Falls from 1st to 3rd | Stays 1st |
| A repost | Falls from 1st to 3rd | Stays 1st |
| A reply under that original | **Removed** | Stays 1st |

X [keeps only the highest-scoring tweet in each conversation](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/filters/dedup_conversation_filter.rs#L8-L49). So a reply under your own original can knock the original out, though it may still appear above the reply as context.

Our test lets every tweet through X’s safety checks. It doesn’t run the duplicate, similarity or ad steps.

## The August change that caused it

**When it started.** In X’s current algorithm, this problem first appears in the [13 August 2026 release](https://github.com/xai-org/x-algorithm/blob/47c1bcdadfe4911568fd6db4f8838b194325beab/home-mixer/scorers/ranking_scorer.rs#L743-L755). That release takes 25% off replies and reposts from accounts the reader follows, but only after choosing which tweet keeps its full score. The cut has been [on by default](https://github.com/xai-org/x-algorithm/blob/47c1bcdadfe4911568fd6db4f8838b194325beab/home-mixer/params/param.rs#L260-L265) in every public update since.

The [January](https://github.com/xai-org/x-algorithm/blob/aaa167b3de8a674587c53545a43c90eaad360010/home-mixer/scorers/oon_scorer.rs#L18-L24) and [May](https://github.com/xai-org/x-algorithm/blob/0bfc2795d308f90032544322747caacd535f75ae/home-mixer/scorers/ranking_scorer.rs#L263-L275) releases had no such cut. For any one reader, all your tweets were treated alike, so this couldn’t happen.

**It has happened before.** X’s previous algorithm had the same flaw for replies. Its [July 2023](https://github.com/twitter/the-algorithm/blob/72eda9a24f815f6d566818cbf8518138e29d83e9/home-mixer/server/src/main/scala/com/twitter/home_mixer/product/scored_tweets/scorer/HeuristicScorer.scala#L26-L42) and [September 2025](https://github.com/twitter/the-algorithm/blob/c54bec0d4e029fe34926ef3258a86ccacc0d0182/home-mixer/server/src/main/scala/com/twitter/home_mixer/product/scored_tweets/scorer/HeuristicScorer.scala#L31-L67) code also [took 25% off replies](https://github.com/twitter/the-algorithm/blob/c54bec0d4e029fe34926ef3258a86ccacc0d0182/home-mixer/server/src/main/scala/com/twitter/home_mixer/product/scored_tweets/param/ScoredTweetsParam.scala#L471-L477) after [choosing the exempt tweet](https://github.com/twitter/the-algorithm/blob/c54bec0d4e029fe34926ef3258a86ccacc0d0182/home-mixer/server/src/main/scala/com/twitter/home_mixer/product/scored_tweets/scorer/ListwiseRescoringProvider.scala#L41-L50). By its formula, our example gives the same 6, 5 and 7. August brought the flaw back and extended it to reposts.

**Why X made the change.** We haven’t found a public explanation from X. Its code calls the cut a [“deboost”](https://github.com/xai-org/x-algorithm/blob/47c1bcdadfe4911568fd6db4f8838b194325beab/home-mixer/scorers/ranking_scorer.rs#L744-L751) for replies and reposts. Our best guess is that X wanted to favor original tweets. A month earlier, it had [boosted original tweets from people you mutually follow](https://github.com/xai-org/x-algorithm/blob/47c1bcdadfe4911568fd6db4f8838b194325beab/docs/BIDIRECTIONAL_BOOST_CHANGE.md?plain=1#L5).

**Why not just reverse it?** That would remove the flaw. Without the extra cut, all of a followed author’s tweets are treated alike. In [separate runs of two million synthetic feeds per setting](Pull-Request/README.md#reproduce), we raised one tweet’s starting score per feed. We saw 38,054 drops with the cut and none without it. X even [has a setting for it](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/params.rs#L277-L282).

But it would also throw away the cut itself, which X still [lists as part of its design](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/README.md?plain=1#L379). Without it, every reply and repost from an account the reader follows would score a third higher on the main feed.

That can push another author down. Say you have an original at 10 and a reply at 9, and Ada has an original at 5. Today your reply finishes at 4.22 and Ada comes second. With the cut off, [your reply finishes at 5.63](Pull-Request/results.txt#L8) and Ada drops to third. **Our fix keeps the cut and removes the flaw.** It leaves this feed alone.

## Why exactly 25%?

None of your tweets can finish above your highest starting score. Raise any one of those starting scores, or post another tweet, and the new leader starts at least as high as the old one. It escapes the repetition penalty and keeps at least 75% of its points.

So your best final score must retain at least 75% of its previous value. [Lean checked that bound](Reply-Paradox/ReplyParadox/Bound.lean#L43-L75). The fall from 8 to 6 shows it’s exact.

**Topic feeds can lose more.** X’s [topic default](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/params.rs#L295-L300) takes 50% off replies and reposts. In our example, your best score falls from 8 to 5. That 37.5% loss is the most you can lose in the exact topic model, because each of your other tweets moves down at most one step in the repetition penalty. Our [author-count guarantee](After-Scoring/ReplyParadox/General.lean#L317-L322) and best-score proof also apply to that model.

In Rust, a positive score so small that the penalties round it to zero can still defeat the fix. [We proved in Lean](Pull-Request/README.md#can-a-topic-score-round-to-zero) that X’s published default formula for fresh scores rules out this particular failure.

## We kept both penalties

We first assigned repetition penalties in order of what each tweet would score on its own. That protected your best score, but [it could push another author out of the top two](Reply-Paradox/README.md#what-diversity-means-here).

[Our exact rule](First-Slot/README.md) changes at most two scores per author. We compare your tweets after individual penalties, before any repetition penalty. If the strongest outscores the tweet currently exempt, the two swap repetition penalties. Ties change nothing. Lean proved three properties of this rule in exact arithmetic.

- **Your best score can’t fall when a starting score rises.** It [always equals your highest standalone score](First-Slot/ReplyParadox/Swap.lean#L175-L220). With the tweets and weights fixed, raising a starting score can’t lower that maximum. [Posting another tweet can’t either](First-Slot/ReplyParadox/Swap.lean#L225-L234).
- **The author count can’t fall when we switch rules.** Give both rules the same tweets. At every cutoff, from the first tweet to the whole list, our ranking includes [at least as many distinct authors](First-Slot/ReplyParadox/TopK.lean#L241-L254).
- **The top scores can’t add up to less.** Pick any cutoff. The final scores above it [total at least as much](First-Slot/ReplyParadox/Total.lean#L162-L166) under our rule as under X’s.

**In the exact model**, the swap moves X’s repetition penalty from your original to your reply. In the example above, your original rises from 5 to 8 and your reply falls from 6 to 3.75. Your better tweet always gains more than the reply loses. On the main feed, the swap only happens when the reply starts level with your original or ahead of it by less than a third. Your best score then gains at most a third. The same goes for reposts.

The [Rust proposal](https://github.com/xai-org/x-algorithm/pull/310) is off by default. It checks the rounded scores and can adjust the lower one or skip a swap.

## What formal verification established

[Asher Feldman](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) used Aeneas to translate an adapted version of X’s Rust scorer into Lean. We [reproduced the reversal](First-Slot/integrations/AgainstAeneas.lean#L48-L63) with his scoring routines and [implemented the swap](First-Slot/integrations/Swap.lean) alongside them.

For the proofs, we wrote an [exact mathematical model](First-Slot/ReplyParadox/Repair.lean#L1-L70) of that scoring step using [X’s published defaults](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/params.rs#L259-L306). Starting scores are nonnegative, individual multipliers range from 0.75 to 1, and input order resolves ties. X says it sets these defaults to its [main production values](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/README.md?plain=1#L436), though experiments can differ.

**The prototype.** [Rust and floating-point Lean agreed bit for bit on 512 batches](First-Slot/verification.txt#L190). Both implementations could still violate the exact model’s guarantees. On three tweets, the old patch changed the first two authors from A B to A A. One score rounded to an exact tie and input order decided the seat.

**The revised PR.** The [new Rust code](Pull-Request/exempt-best-post.patch) requires the secondary score to fall strictly on a change and caps its loss at the leader’s gain. [Charon and Aeneas translated the two Rust functions](Pull-Request/Lean/Rounding.lean) into Lean. We proved they return safely on every bit pattern. Given the correct original leader, stable input positions and only those pair updates, [Lean proves](Pull-Request/Lean/Bridge.lean) that switching rules never lowers an author’s best score. At every cutoff, it preserves or increases both the author count and the exact sum of the rounded scores.

**Raising one starting score is a separate comparison.** On each input, the author’s highest standalone score must already be attained or be passed to an eligible update. If that target rises or stays level, the verified update protects the author’s best score. We haven’t proved that the surrounding Rust always meets these conditions. The [proof and replays](Pull-Request/README.md) spell out the limits, including zero scores. The floating-point inputs, author grouping, writes back to the batch and compiled binary are outside the extraction.

**Which version of X’s code?** Asher’s translation and those 512 batches use [X’s 11 December release](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d). The functions that apply both penalties, and the defaults we use, are identical in the [24 December release](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L393-L572), the latest when we checked on 25 December 2026. [The same script](Pull-Request/README.md) runs the three tweets above through that release’s Rust scorer, with and without our fix, and gets the same scores.

## Would X want this change?

We [reviewed X’s public statements, code and experiments](Relative-Drop/X-Ranking-Evidence.md) to follow its objectives as closely as possible. We found no public formula for how X weighs them.

In its [10 April 2025 response to the UK House of Commons, page 19](https://committees.parliament.uk/publications/52491/documents/291727/default/#page=19), X stated its goal explicitly.

> Author Diversity: Avoid too many consecutive posts from a single author.

**The goal is X’s. The guarantee at every cutoff is ours.** Counting authors captures only part of that goal. Compare **A B B A** with **A B A B**. Both lists have the same author count at every cutoff. Only the first puts two tweets by B together.

**Our fix usually means fewer back-to-back tweets.** In [200,000 random synthetic feeds](First-Slot/back_to_back.py), it changed the scores in 43,451. Among those, back-to-back repeats fell in about 26% and rose in about 3%. Nearly every rise was by a single pair. On longer feeds of 30 to 50 tweets the gap was smaller, but repeats still fell in 7% and rose in 2%. Real feeds could differ.

**It can occasionally add a pair.** Take five tweets by three authors.

| Tweet | Starting score | X’s final score | Our final score |
|---|---:|---:|---:|
| C’s first reply | 38 | 28.5 | 17.81 |
| C’s original | 34 | 21.25 | **34** |
| A’s reply | 33 | 24.75 | 24.75 |
| C’s second reply | 30 | 9.84 | 9.84 |
| B’s original | 19 | 19 | 19 |

X ranks them **C A C B C**. We rank them **C A B C C**. B moves up a place, but C’s last two tweets now sit together.

Even the author count can fall after scoring. X [keeps one winner per conversation](After-Scoring/README.md). If the swap lets your original beat Ada’s reply in one thread and you already win another, a page with two authors now has one.

We tried [selecting authors and threads together](Thread-Choice/README.md) and found [a genuine trade-off](Relevance/README.md). Maximizing total relevance can replace your 10-point tweet with your 4-point tweet precisely because the latter rose from 1 to 4.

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

**Would readers prefer it?** We don’t know. Someone stopping at position 40 would miss a tweet we moved from 36 to 46. We couldn’t see X’s scores. [Our proposed test for X](Feed-Pilot/X-request.md) covers the six-criteria rule above. It would measure how often those improvements survive the filters and what they cost in X’s own scores.

## AI review

Opus 5.6, an AI model made by Anthropic, reviewed this repository on 25 December 2026 at commit [273caba](https://github.com/appamaada/x-ranking-verification/tree/273cabad306c82bd109cdfbafa74c7ca6c92851a).

- **Proofs.** It rebuilt all ten Lean chapters. Every audited theorem used only Lean’s standard axioms, apart from the floating-point checks that also trust compiled code.
- **X’s code.** It ran all seven upstream replays. It also put 2 million random score increases per setting through X’s Rust scorer, for both the 11 and 24 December releases. The worst loss was 25% with the main feed’s defaults and 37.5% with the topic feed’s.
- **Our fix.** It wrote its own version of both rules and compared them on 300,000 random feeds within our model’s limits. The fix never lowered an author’s best score after a score increase, or the author count at any cutoff.
- **Historical feeds.** It reproduced the 1,325-feed results from the original dataset.

**What the review didn’t cover.** Opus 5.6 read the main scoring and feed theorems closely. For the other chapters, it checked only that the proofs compile and the tests pass. It couldn’t check our transcription of the 105-tweet feed, X’s live settings or what readers would prefer.

After the review, Opus 5.6 wrote the [pull request to X and its check](Pull-Request/README.md), the [proof about total scores](First-Slot/ReplyParadox/Total.lean), [the back-to-back test](First-Slot/back_to_back.py), the [test of X’s later steps](After-Scoring/paradox.sh) and this section. It also drafted the problem statement at the top and the passages here on starting scores, X’s later steps, X’s production settings, X’s latest release, the August change and X’s older algorithm, why we kept the cut, reposts, topic feeds, back-to-back tweets and how the fix affects replies. The subsequent rounding fixes, extracted proofs and revised text are outside the scope of that review. This isn’t human peer review or an endorsement by Anthropic.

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

Follow [First Slot’s setup instructions](First-Slot/README.md#reproduce) and export `X_FORMALIZE` as the absolute path of the prepared checkout. Fetch the second X revision while keeping the first checked out. This runs the Rust check, checks the proofs against the saved Aeneas translation and runs the [test of X’s later steps](After-Scoring/paradox.sh). For a [fresh translation from Rust](Pull-Request/README.md#reproduce), also install the pinned Charon and Aeneas release and set `REEXTRACT=1`.

```sh
git -C "$X_FORMALIZE/vendor/x-algorithm" fetch origin 303c941ad2758d42e51c1224782d25782e9dcdb6
sh verify.sh
```

For the [historical pilot](Feed-Pilot/README.md), export `FEED_ARCHIVE` as the path to the [original Figshare ZIP](https://ndownloader.figshare.com/files/59841197) and `PILOT_PYTHON` as the path to a Python interpreter with pandas 2.2.3. Run `sh verify.sh` again. The [100-post study](Feed-Study/README.md) runs separately.

```sh
"$PILOT_PYTHON" -B Feed-Study/study.py "$FEED_ARCHIVE" --historical
```

</details>
