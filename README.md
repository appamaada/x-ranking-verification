# The reply paradox

*By [Sacha](https://github.com/appamaada) and OpenAI Codex*

## TL;DR

We used **formal verification** to prove when a change to X’s ranking rules protects authors and how far we could reduce repetition in a real feed. Lean, a computer program that checks mathematical proofs, verified each step.

**Can a better reply hurt your ranking?** Yes. In a controlled test of X’s published code, your original tweet ranked **1st**. We increased one number, the predicted chance that a reader would respond to your reply. Now **100 other authors outranked both of your tweets**.

X gave your reply the only spot exempt from the repeat-author penalty. Your original lost points, and the reply still paid its own penalty. We changed which tweet gets the first penalty and proved in Lean that this prevents the drop at the scoring stage. Later filters can still undo the fix.

**Can we make a real feed less repetitive without replacing any tweets?** Yes. In Sacha’s For You feed, the same author appeared at positions 34 and 36. We moved just five tweets in an offline copy of that 105-tweet feed. Afterwards, **every 12 consecutive tweets came from 12 different authors**.

We proved that 12 was the best possible under three rules. No tweet could move more than ten places. Each author kept their first spot. Each author’s own tweets stayed in order.

[Start with the three tweets](Reply-Paradox/README.md) · [Inspect the final proof](Rolling-Windows/Main.lean) · [Reproduce the results](#reproduce-the-results)

## What did formal verification add?

**One example can expose a flaw.** We reproduced the 100-place drop in X’s published Rust code and [ran the same case in Lean](First-Slot/integrations/AgainstAeneas.lean#L80) using the [Lean translation of the adapted Rust scorer](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) from Asher Feldman’s project. That establishes that the drop can happen in this configuration. It tells us nothing about how often it happens.

**A fix has to work beyond that example.** We [reused Feldman’s scoring routines](First-Slot/integrations/Swap.lean) to model the change. We then wrote a [mathematical model](First-Slot/ReplyParadox/Swap.lean#L205) of our rule. Give an author any number of tweets with nonnegative scores and weights. Hold the weights and discount schedule fixed. Lean checked our proof that raising any of those scores can never lower the author’s best final score. Under the [conditions of our second proof](First-Slot/ReplyParadox/TopK.lean#L251), the first 10 tweets still show at least as many authors as before, and the same holds for any other cutoff. Both guarantees apply before conversation filtering.

**Could a different ordering guarantee 13 distinct authors in a row?** Lean checked that [our search covered every legal reordering](Rolling-Windows/Reduction.lean) of the 105 posts. The [spacing proof](Rolling-Windows/Spacing.lean) establishes two facts under the ten-place limit. Our ordering works for every stretch of 12. Every allowed ordering has at least one stretch of 13 with a repeated author. Together, those facts prove that 12 is optimal for this feed.

These proofs apply to the stated models. We separately [compared Rust and Lean on 512 batches](First-Slot/verification.txt). Agreement on those tests leaves open whether the compiled Rust code and the model agree on every possible input.

## 1. How a better reply costs you a hundred places

This started with [Asher Feldman’s post](https://x.com/asherdfeldman/status/2132595164946510249) and [his formalization of X’s scoring code](https://asherfeldman.com/blog/x-algorithm/). Feldman used Aeneas to translate an adapted Rust scorer into Lean and proved that its batch computation agrees with a mathematical specification under explicit assumptions. We wanted to know what that specification implied for someone posting on X.

We ran the scorer twice on the same set of tweets. We changed a single prediction, the probability that a reader would respond to your reply. It went from `0.07999999999999999` to `0.08`, the smallest increase the scorer can represent at that value. Your best rank fell from first to 101st. Nobody else’s score changed.

Here’s why, using three tweets and rounder numbers. The reader follows both authors. In the [scoring configuration we studied](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/xai-value-model/scoring.rs#L440-L492), two rules interact.

- To limit repetition, the second tweet from one author keeps 62.5% of its score.
- A reply keeps 75% of its score.

The scorer decides which tweet is second **before** applying the reply penalty.

| Tweet | Starting score | Final score before | Final score after |
|---|---:|---:|---:|
| Your original | 8 | **8** | 5 |
| Your reply | 7.9 → 8.1 | 3.703125 | 6.075 |
| Ada’s original | 7 | 7 | **7** |

Your reply edges ahead of your original and takes the one slot exempt from the repetition penalty. Your original falls to 5. The reply then pays its own penalty and ends up below Ada. Give 100 other authors one tweet worth 7 apiece and they all pass you.

The [exact proof](Reply-Paradox/ReplyParadox/Bound.lean) bounds the loss in your best score at 25% under these assumptions. The bound is tight. There is no corresponding bound on how many other tweets can fit in the gap. This is the rank **before** later filters. We have no estimate of how often the reversal reaches a reader’s screen.

## 2. A fix that survived a proof and failed a filter

We first assigned the repetition discounts in order of what each tweet would score on its own. That protected the author’s best score. It could also lift a third tweet past somebody else’s only appearance in the top two.

Our [second fix](First-Slot/README.md) asks which of your tweets would score highest if it were the only one you wrote. If that tweet beats the one currently exempt from the repetition penalty, the two swap penalties. The rest stay put. We proved that the top two, the top ten, and indeed the top *k* for any *k* contain at least as many authors as before. We then [varied the penalties](After-Scoring/README.md) to find which assumptions actually matter. For two distinct individual weights and a nonincreasing repetition schedule, strictly positive repetition factors suffice even with ties and zero scores.

Then we ran the next stage. X’s [conversation filter](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/filters/dedup_conversation_filter.rs#L8-L49) keeps one winner per conversation. Suppose Ada’s reply competes with your original, while your other reply is in a separate thread. Our fix lets your original beat Ada. Your other reply also survives. A page that had two authors now has one.

The proof still holds at the stage where we proved it. **We had counted the wrong list.**

## 3. Which objective were we optimizing?

We tried selecting authors and conversations together. In [Thread Choice](Thread-Choice/README.md), each tweet connects an author to a thread. A matching picks tweets that share neither. That lets us maximize the number of authors while respecting the conversation limit.

Then we asked for the highest total relevance as well. A two-thread example [shows the conflict](Relevance/README.md). You and Ada can each occupy one of two places.

| Author | Thread X | Thread Y |
|---|---:|---:|
| You | 10 | 1 → 4 |
| Ada | 9 | 2 |

At first, the best pair scores 10 + 2 = 12. After your weaker tweet improves, the best pair scores 9 + 4 = 13. Maximizing the total now replaces your 10 with your 4.

We looked for [a rule that could always take the best safe upgrade](Greatest-Upgrade/README.md), tried [discounting only repetitions actually shown](Diminishing-Returns/README.md), and even [allowed an improving author to lose as much as under X](Relative-Drop/README.md). Each requirement ruled out some combinations of guarantees. The chapters give the precise assumptions and counterexamples.

A more basic question kept coming back. **Why should X maximize our sum?** If the goal is to maximize the sum of X’s already adjusted scores on a fixed shortlist, one tweet per thread, taking the best tweet in each thread and then the highest-scoring winners is already optimal. Our alternative charged a repetition penalty only for posts the reader would actually see. X’s scorer can charge it for a post that later disappears. That distinction changes which page wins.

We [looked for evidence of X’s intent](Relative-Drop/X-Ranking-Evidence.md). X’s response to a UK parliamentary committee discusses consecutive posts from one author. The published Rust code measures unique authors, the largest author share and concentration. That gave us reasons to care about several things and no exchange rate between them.

Until then, we had compared the same rule before and after a tweet improved. Now we held the input fixed and compared two rankings. [Six Measures](Six-Measures/README.md) proves that a rule can keep the baseline unless it strictly improves all six groups at once, and gives concrete inputs where it does. Those groups cover relevance, representation, concentration, adjacent repetitions, first appearances and each author’s best displayed score. In one example all six improve while the adjusted score at every rank stays exactly the same. That depends on a tie. A tie-free example costs 3.875 adjusted points. Whether X routinely has the right alternative candidates remains an empirical question.

## 4. The test that scored perfectly and missed the problem

We could see the tweets X displayed. We could not see the candidates it rejected or their internal relevance scores. But we could test one part of the hypothesis using just the order of the authors.

We examined the first 35 posts in each of [1,338 historical snapshots](Feed-Pilot/README.md) collected from 915 participants [in 2023](https://doi.org/10.6084/m9.figshare.28033772). In **246 snapshots (18.4%)**, a single swap reduced adjacent repeats. It preserved the first appearance of each author, their own tweet order and the concentration safeguards at every prefix. That is a result about one specific swap on historical feeds.

On our own 105-post sample, we found **zero adjacent repeats**. The first 35 posts came from 35 different authors. On that definition, the feed was already perfect. We could already rule out a strict six-way gain here, because there was no adjacent repeat left to remove.

But look at positions **34, 35 and 36**. They read **A, B, A**. The same author appeared twice with just one tweet in between. The boundary at 35 had hidden the repeat, and an adjacency test would miss it even without the boundary.

## 5. Every possible place a reader could start and stop

A reader could start at tweet 34 and stop at 36, read the first ten, or scroll through all 105. We call each possible stretch a **window**. There are 5,565 of them. We compared each window with the same positions after reordering. For each one we required at least as many authors, no greater share for the most frequent author, and no greater sum of squared author shares (HHI). We kept the same tweets, fixed every author’s first position, preserved each author’s tweet order and put a cap on how far any tweet could move.

| Maximum move per tweet | Windows gaining authors | 35-post windows with 35 authors | Fewest posts between repeats |
|---|---:|---:|---:|
| 0–5 ranks | 0 | 38 of 71 | 1 |
| 6–9 ranks | 120 | 38 of 71 | 1 |
| **10–42 ranks** | **656** | **48 of 71** | **11** |
| 43 ranks or more | 920 | 56 of 71 | 19 |

At ten ranks, just five tweets move. Tweets 36 and 46 exchange places. Tweet 79 goes to 83, 83 goes to 89, and 89 goes to 79. Positions 34–36 now contain three different authors. The closest repeat is at positions 34 and 46, with eleven other tweets in between. [Lean proves](Rolling-Windows/Spacing.lean) that every ordering allowed by the ten-place limit and the author rules has at least one run of 13 tweets with a repeated author. So 12 is the longest run we can guarantee everywhere at this cap.

The same ordering gives 656 windows more authors. [Lean also proves](Rolling-Windows/Main.lean) that getting a 657th window requires letting at least one tweet move **43 places**.

For this sample, we proved something stronger than a maximum count. At each cap, one ordering matches or beats every permitted alternative on all three measures in every window individually. Even a competitor willing to make other windows worse cannot beat it on a single one. No choice of weights for short versus long windows is needed.

Why was an exhaustive proof practical? There were 100 authors. Fixing every first appearance fixed 100 tweets. Of the 120 ways to place the remaining five, only 60 respected the authors’ own order. [Lean proves this reduction is complete](Rolling-Windows/Reduction.lean) and [connects the fast window calculation to direct counts](Rolling-Windows/Semantics.lean). A [separate Python replay](Rolling-Windows/replay.py) checks every interval directly.

### What holds on other feeds?

The [general solver](Rolling-Windows/Arbitrary.lean) maximizes the number of windows gaining authors while protecting every window on all three measures. It is an exhaustive reference implementation with factorial worst-case cost.

The stronger result has a [six-tweet counterexample](Rolling-Windows/Counterexample.lean). Start with **A B C C B A** and allow each tweet to move one place. Swapping the last two improves positions 2–5. Swapping the fourth and fifth improves positions 3–4. Each swap is safe. No permitted ordering gets both gains.

## What this leaves open

A person who stops scrolling at rank 40 might miss a tweet we moved from 36 to 46. Keeping every post preserves any fixed sum of post scores over the whole sample. It cannot tell us what that reader lost. A real reranker would also have to respect conversation context, eligibility and serving boundaries. The 5,565 windows overlap and all come from a single feed.

The next test we would run is a [replay on complete candidate pools](Feed-Pilot/X-request.md), with X’s own scores and downstream filters. We would measure how often a safe change survives all the way to the screen and how much relevance readers see at different stopping points.

## Reproduce the results

For the final experiment, open [Rolling-Windows.html](Rolling-Windows/Rolling-Windows.html) locally after cloning. The slider changes the displacement cap and the inspector lets you choose any window. No account or network connection is needed. The [full chapter](Rolling-Windows/README.md) maps each result to its theorem.

With elan, Lean 4.34.0 and Python 3.9 or later installed, run the final proof, axiom checks and independent replay.

```sh
sh Rolling-Windows/verify.sh
```

For all ten Lean chapters, also install Rust with edition 2024 support and a native linker. Install Node.js to include all eight demo checks.

```sh
sh verify.sh
```

The root script builds in a temporary directory. Two additional checks use external inputs.

- **Source integrations.** Follow [First Slot’s setup instructions](First-Slot/README.md#reproduce) and set `X_FORMALIZE` to the absolute path of the prepared checkout. The later replays also need [X’s second revision](https://github.com/xai-org/x-algorithm/tree/303c941ad2758d42e51c1224782d25782e9dcdb6). Keep the original checkout at the first revision. The command below fetches the second without changing the working tree.
- **Historical replay.** Set `FEED_ARCHIVE` to the [original Figshare ZIP](https://ndownloader.figshare.com/files/59841197) and `PILOT_PYTHON` to a Python interpreter with pandas. Only aggregate results and the anonymous position pattern are included here.

```sh
# After completing the source setup above and exporting X_FORMALIZE
git -C "$X_FORMALIZE/vendor/x-algorithm" fetch origin 303c941ad2758d42e51c1224782d25782e9dcdb6
sh verify.sh
```

### Credits and verification boundary

The starting points are [Asher Feldman’s x-formalize](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) and [X’s published algorithm](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d). The individual chapters retain upstream license and attribution files where applicable.

The final rolling-window proofs use only standard Lean axioms. Earlier chapters distinguish exact rational proofs, conditional results about adapted Rust extracted through Aeneas, concrete floating-point checks using native compilation, and differential tests. The [first-slot tests](First-Slot/verification.txt) matched Rust and Lean bit for bit on 512 batches. We have no universal equivalence proof for a compiled production binary. X’s live parameters and internal objectives remain unknown.
