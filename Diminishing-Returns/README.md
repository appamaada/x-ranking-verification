# The price of keeping your best tweet

[Try the three tweets](Diminishing-Returns.html) · [Lean theorem](Proof/Price.lean) · [Working selector](policies.py) · [Verification log](verification.txt) · [Rust replay](replay.txt)

**Can an algorithm match or beat X’s score on every input and ensure that improving your tweets never hurts you?** The answer depends on what must be protected. We can always protect your visibility and first position under the page objective below. Protecting your strongest displayed tweet as well makes the universal claim impossible. The obstruction already occurs with two authors, two places and three tweets.

| Fixed candidate pool | Best possible page value | Visibility and first place protected | Best displayed score protected |
|---|---|---|---|
| Every tweet has its own thread | Always | Yes | Yes |
| Arbitrary thread overlap, order by exclusion | Always | Yes | No |
| The three-tweet arrangement, exact cutoff rule | At least 86.930639…% of optimum, sharp | Yes | Yes |

Here first place means the position of an author's first tweet. Our new objective has no minimum number of authors.

## What counts as value?

A standalone score is the candidate's nonnegative score **after** individual adjustments such as the reply factor, **before** any repeat-author penalty. For each author, sort just their selected tweets by standalone score, highest first. Count their first tweet at 100%, their second at 62.5%, their third at 43.75% and so on. Add the contributions for all authors. Formally, for the j-th strongest selected tweet by author a, starting from j = 0,

    U(P) = sum over authors a and selected ranks j of d(j) × score(a,j)
    d(j) = 1/4 + (3/4) × (1/2)^j.

This is our mathematical interpretation of a diminishing benefit from seeing the same author again. **X has not established this as its production objective.** Its [published scorer](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/xai-value-model/scoring.rs#L313-L343) assigns author slots over the candidate pool. It orders by a score that precedes the individual reply adjustment. The [conversation filter](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/filters/dedup_conversation_filter.rs#L8-L49) can subsequently remove a tweet that consumed an author slot.

If instead we freeze the exact adjusted numbers X already assigned, and the task is simply to maximize their sum on the same eligible shortlist with one winner per thread, keeping each thread's best and then taking the highest k is already optimal. Replacing a thread winner by anything weaker cannot help. This distinction matters for every improvement claim below.

The page contains as many tweets as possible up to a fixed cap, one per thread. Eligibility, IDs, authors, threads, cap, multipliers and tie rules stay fixed. Only scores of one author can rise. The score of a set is independent of its display order. We do not model position-specific exposure, later reranking, new candidates, conversation expansion, engagement changes or reader satisfaction.

## Why three tweets settle the question

Imagine two places. Your original scores 56. Ada's reply to it scores 45. Your reply elsewhere improves from 24 to 48. The scores already include the 75% reply multiplier. The only possible full pages contain your reply plus one winner from the shared thread.

| Your other reply | Both yours, 56 + 0.625 × reply | Ada and you, 45 + reply | Published components | Best possible |
|---|---:|---:|---|---:|
| 24 | 71 | 69 | Both yours | 71 |
| 36 | 78.5 | 81 | Both yours | 81 |
| 48 | 86 | 93 | Ada and you | 93 |

At 24 and 48 the published components select the unique best set. Any policy at least as good must make the same selections. Your best displayed score falls from 56 to 48. No rearrangement can repair the loss. Even allowing a randomized selector to match the endpoint scores in expectation would force the same unique winners with probability one.

At 36 the page optimizer strictly improves on the baseline, 81 versus 78.5. It has already switched to Ada because 45 + y first overtakes 56 + 0.625y at y = 29⅓. The baseline waits for the reply's raw score y / 0.75 to pass 56, or y > 42. The reply then takes your first author slot and your original's adjusted score falls to 35, below Ada's 45.

The example uses a shortlist large enough to admit all three candidates. The [Rust replay](replay.txt) also fills 33 places with fresh, positive singleton authors, forming two 35-tweet pages. Their common value cancels in the comparison. The repeat-author formula is applied afresh when evaluating each possible page.

A second example removes all differences in individual multipliers. With three places, every candidate is a reply. Add a third thread with Ben at 100 and another reply of yours rising from 20 to 64. The high reply loses to Ben yet takes your best slot in the scoring pool. The four possible pages have values 171, 169, 79.75, 81.5 before and 186, 193, 120, 139 after. The [Lean proof](Proof/Homogeneous.lean) shows the conflict even when protection is required only for single-tweet changes, by composing two such steps.

## A strict improvement if we protect the author's position

[policies.py](policies.py) chooses a rule using only fixed thread information.

**Distinct threads.** Assign repeat penalties in descending order of standalone score within each author, breaking ties by lower ID. Rank globally by discounted score, then standalone score, then lower ID. The best tweet of an improving author therefore cannot move down. With nonnegative scores and decreasing nonnegative multipliers, each author's successive contributions form a decreasing list. Any selection taking n tweets from an author can do no better than that author's strongest n. Taking the largest k contributions across the lists achieves the optimum. The [proof](Proof/Bridge.lean) covers the actual sorted list and cutoff, including ties.

For two available places, take your original at 8, your reply at 8.1 × 0.75 and Ada at 7. X's order awards your reply the first slot, giving a page worth 13.075. Our rule returns your original and Ada, worth 15. [Lean checks this strict gain](Proof/Independent.lean).

**Overlapping threads.** Pick the feasible set with the highest utility. Resolve ties by a fixed page ID. For every winning author compute the best full page excluding that author. Sort those authors by increasing value of this alternative, breaking ties using the alternative's page key and then the author ID. Put irreplaceable authors first. Show each author's strongest selected tweet in that order, then append remaining tweets.

Why does this protect rank? If you improve, every feasible page containing you can only gain. All pages without you stay fixed. The winning page therefore cannot switch to a page that excludes you. The best alternative without you is unchanged, and the best alternative without anyone else can only improve. An author who previously lost a place to you cannot overtake you. A previously absent author had an exclusion alternative equal to the old winning page, so they cannot jump ahead either. Stable page keys handle ties. The proof works for arbitrary fixed finite feasible families. It does not assert that the best selected tweet for a given author stays as strong.

The exact [Python implementation](optimizer.py) avoids enumerating pages. It matches author slots to threads with weight equal to the slot multiplier times the best standalone score for that author in the thread. Swapping two inverted scores can only improve the sum. Leaving an earlier slot vacant cannot help. Thus maximizing matching weight yields the desired set. A bit per tweet breaks ties in favor of including earlier IDs. The solver repeats the optimization once per winning author with that author excluded, keeping the original size. It uses exact integer arithmetic with a common denominator. This reference implementation makes no claim about serving latency.

## The exact cost of protecting all three properties

Here we consider **only** the two-thread arrangement with a shared original x versus Ada's a, and the sole candidate y in the other thread. All three scores may vary. Let d be the second-tweet multiplier, 0 ≤ d < 1. Let w be the individual reply multiplier, 0 < w < 1. For a target fraction t between zero and one the [Lean result](Proof/Price.lean) is

    A fully protective rule can always match at least t times baseline value
    if and only if t(1+t) ≤ 1+d.

Equivalently the best guarantee is r = (√(5+4d) − 1) / 2. At d = 5/8 this is approximately **0.869306394**. The quantity 1 − r is a worst-case shortfall of about 13.07% on this arrangement. It measures neither an average nor the worst loss on larger arbitrary feeds.

**Achievability.** Pick your original exactly when a(a+x) ≤ (1+d)x², equivalently a ≤ rx. Always show you first. Your other reply cannot change the decision in the shared thread. If your original improves it can only win more often. Ada cannot be dropped by improving her own score. The rule reaches fraction r even against the better feasible page, for all nonnegative scores. It uses an exact quadratic comparison without rounding the square root.

**Why more is impossible.** Normalize x to 1. Take a close to r. Raise y from just above zero to just below 1. The published baseline starts with both yours and ends with Ada, since d < a < 1 and y crosses w. A rule choosing Ada early tends toward a ratio a at the start. A rule keeping your original early must keep it at the end or your best score drops. Its late ratio tends toward (1+d)/(1+a). The two bounds meet at r. The proof uses explicit rational perturbations for every target above the boundary. It needs only best-score protection, leaving arbitrary display order.

The Lean statement uses rational inputs and rational target fractions. The same executable cutoff meets every rational target up to the boundary. The square-root expression follows by solving the quadratic. No rounding convention is part of the proof.

## Reproduce

From the extracted folder, use Lean 4.34.0 via elan, Python 3.9 or later, Node 18 or later and a POSIX shell. No external Lean, Python or Node dependencies are needed.

```sh
./verify.sh
python3 optimizer.py
```

If Node is outside PATH, set NODE to its executable. The [log](verification.txt) records the Lean build, axiom checks, exact comparisons and simulated controls. The solver is separately tested against exhaustive enumeration on small pools, including ties, repeat authors and multiple tweets by one author in a thread. Cross-checks compare the exact objective, selected set and ordered IDs with the Lean evaluation on 2,698 fixtures. Another 2,458 cases compare the independent selector and three-tweet rule with Lean.

For the optional [Rust replay](replay.sh), use a Rust compiler with edition 2024 support, Git, tar and sed. Supply local repositories holding [Feldman's pinned object](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) and [X's pinned object](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d).

```sh
./replay.sh "$HOME/x-formalize" "$HOME/x-formalize/vendor/x-algorithm"
```

The script exports the objects to a temporary directory, compiles selected scorer, selector and filter components with local service stand-ins, and uses synthetic cached scores and predicted reply probabilities. All authors are followed and all visibility verdicts allow. The carousel and optional rerankers do not intervene. The [top-50 gate and final 35 cap](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/params/config.rs#L18-L24) are preserved. In the all-reply cached replay, scores are uniformly scaled by 0.75, keeping all synthetic probability inputs within range. The 564 checks count permutations and fixture variants, not independent samples of real feeds. No live requests are made. Neither the Python implementation nor the compiled Rust binary has been proved equivalent to Lean on all inputs.

## Proof map

All names begin with `Diminishing.`. [Audit.lean](Audit.lean) checks 28 statements for axiom dependencies.

| Topic | Main statement |
|---|---|
| Sharp lower bound, upper bound and impossibility | [Price.sharp, Price.floor, Price.ceiling, Price.impossible](Proof/Price.lean) |
| Strict improvement with overlapping threads | [Gain.dominates, Gain.strict_gain](Proof/Gain.lean) |
| All individual multipliers equal | [Homogeneous.impossible](Proof/Homogeneous.lean) |
| Winning key, monotone visibility and rank | [Exclusion.optimal, Exclusion.protection](Proof/Exclusion.lean) |
| Sorted utility rises under score improvements | [ValueRise.improves, ValueRise.protection](Proof/ValueRise.lean) |
| Independent author lists and greedy optimality | [Optimum.greedy_optimal](Proof/Optimum.lean) |
| Protection by the actual sort and cutoff | [Protection.monotone](Proof/Protection.lean) |
| The same selector maximizes utility | [Bridge.page_optimal](Proof/Bridge.lean) |
| Strict improvement on independent threads | [Independent.strict_gain](Proof/Independent.lean) |
