# How much relevance must a fair feed give up?

[Try the interactive examples](Relevance.html) · [Read the strongest two-author theorem](Proof/OptimalPair.lean) · [See the verification log](verification.txt)

An improvement to a tweet can make a sum-maximizing feed give its author a worse tweet. **There is no rule that gets the highest total on every input while keeping both guarantees.** But on a two-author, two-thread example we can identify every point we can recover without losing a point elsewhere. For general pages we can prove a sharp worst-case fraction under a common ordering convention.

## The rules of the experiment

A tweet has a fixed ID, author, conversation thread, eligibility decision and standalone score. A page fills as many positions as possible up to a fixed limit K. Each eligible tweet is available once and a conversation can appear at most once. We require both of the following.

1. **Maximum diversity at every cutoff.** The first j tweets must show as many distinct authors as the first j positions of any valid competing page, for every j.
2. **Protection for an improving author.** If the scores of any subset of an author's tweets go up and everything else stays fixed, a previously displayed author must stay on the page. Neither their first returned position nor their best displayed standalone score can get worse.

Relevance here is the **sum of standalone scores**, with equal weight on every slot. It measures neither reading time nor satisfaction. Let M be the maximum number of authors that fit. OPT is the highest total for a valid page with M authors at the same cap. We can put a representative of every author first, so requiring maximum diversity at every cutoff leaves OPT unchanged. OPT optimizes each snapshot separately and can violate the second guarantee.

[Thread Choice](choice.rs) is the original baseline. Find M, then visit tweets by descending score and ascending stable ID. Keep each tweet if a full set of M distinct authors on distinct threads is still possible around all choices so far. Show these representatives first, then take the best remaining tweets on unused threads up to the cap. The exact [Lean model](Proof/Pipeline.lean) includes eligibility validation and refill.

## One point an optimizer cannot always take

A reader can see two tweets. Sacha and Ada each have one in each thread. Only Sacha's Y score changes.

| Author | X | Y before | Y after |
|---|---:|---:|---:|
| Sacha | 10 | 1 | 4 |
| Ada | 9 | 2 | 2 |

| Pair | Before | After |
|---|---:|---:|
| Sacha X and Ada Y | **12** | 12 |
| Sacha Y and Ada X | 10 | **13** |

Switching to the new winner drops Sacha's displayed score from 10 to 4. Sorting by score would also move Sacha from first to second. Reordering cannot repair the score drop.

There is a stronger objection. A policy that always picks the first pair and sorts it by score is safe. So is one that always picks the other pair and sorts it. Beating or tying *all other safe policies* on every input would require winning both columns. [Lean rules that out](Proof/Pointwise.lean) even when the policy can choose any order. If we insist on 12 before, the one-point shortfall after is unavoidable. We could earn 13 after by taking 10 before instead.

## Seven points we can recover

Keep the same four tweets and set both of Sacha's scores to 10. Throughout this section, IDs increase in the order Sacha X, Sacha Y, Ada X, Ada Y. The baseline uses the first 10 and gets 10 + 2. Using the second 10 gives 10 + 9. Both authors keep their places.

**Best Pair** gives the author with the highest available score their maximum. Sacha goes first on a tie between authors. If the leading author has two equally strong tweets, take the assignment giving the other author the better score. If still tied, take Sacha X and Ada Y.

[The implementation](best_pair.rs) deliberately has just four inputs. [Lean verifies](Proof/BestPair.lean) both guarantees, descending display order and a total at least as high as Thread Choice's on every input to this fixed batch. The [strongest theorem](Proof/OptimalPair.lean), `best_safe_upgrade`, goes further.

> Require a rule to match or exceed Thread Choice's total on **every** nonnegative score profile for these four tweets. Among rules satisfying this additional requirement and the two guarantees, Best Pair achieves the highest total at **each** profile.

The extra requirement gives a precise meaning to a cost-free upgrade. It is an additional design choice. On unrelated candidate pools we can keep Thread Choice since the guarantees compare only snapshots of the same pool. The theorem does not establish a greatest upgrade for every graph or every ID order.

### Why the tie-break takes every available point under that requirement

Suppose the leading author has score H on their strongest tweet and strictly less on the other. Temporarily reduce the other tweet to zero. At these scores the baseline takes H. The competing pair can earn at most H. Unless the two totals tie, any policy that never loses to the baseline must give the leader H.

In the exceptional tie, the rival author could get H in the same thread while both alternatives score zero. Raise just the rival's zero to H/2. Choosing the leader's H now strictly wins. If the rival had held H before, this would cut their displayed score in half. The rival therefore couldn't have held it at the tie. Here H is positive because the leader had a strict personal maximum.

Now restore the leader's other tweet to its original value. It is still below H. The leader cannot lose H after their score rises. This forces the assignment whenever the leader has a strict personal maximum. When the leader has two equal maxima, Best Pair already takes the higher total of the only two assignments.

## The worst case for general pages

For nonnegative standalone scores, the [lower bound](Proof/Ratio.lean) is

**OPT ≤ M × total returned by Thread Choice.**

This also covers spare places filled by repeated authors. For M = 1 the baseline is optimal. The empty page has zero total, so there is no quotient to calculate. The benchmark already includes the diversity requirement. Against an unconstrained score-only page, even a positive constant fraction can fail.

**Why the bound holds.** Every tweet in a maximum-coverage competitor can stand for its author in some maximum matching. Thread Choice therefore has a representative worth at least as much as any one competing tweet. At most M competing tweets can occupy the representative threads. Among the others, the best available extra tweets cover the remaining positions. More precisely, if U is the best representative score and E is the sum of the selected extras, then OPT ≤ M × U + E. The proof pairs off enough competing tweets from unused threads to handle the page limit even when many threads are available.

### Why a stronger uniform guarantee fails with score ordering

Add one order condition. Whenever **all** authors on a page are distinct, show those tweets by descending score. No condition on ties or pages with repeat authors is needed for the obstruction. Thread Choice satisfies this, as does Best Pair. The condition is separate from the two original guarantees.

For any k ≥ 2, give k authors a page of k places. Author i posts on thread i and the next thread around a circle. Only two assignments show everyone. One shift forces all the others to shift. Call the assignments X and Y. At k = 5 they start like this, with H much larger than 5.

| Author | X | Initial Y | Final Y if X wins initially |
|---|---:|---:|---:|
| 1 | H | 0 | H − 1 |
| 2 | 3 | 3 | H − 2 |
| 3 | 2 | 2 | H − 3 |
| 4 | 1 | 1 | H − 4 |
| 5 | 0 | H | H |

If the rule chooses X, raise Y's scores one at a time down the final column. Switching on the first change would put author 1 second. Switching on the next change would put author 2 third. Each switch would cost the improving author one position. The rule must keep X. If it chose Y initially, interchange the two sides and the two end authors in the construction. This accounts for both decisions without assuming the rule treats authors symmetrically.

In general the retained total is H + (k − 2)(k − 1)/2. The alternative earns kH − k(k − 1)/2. The ratio tends to 1/k as H grows. A common rescaling gives the same adversarial argument for arbitrarily precise scores between 0 and 1, by applying the rule to all profiles on that rescaled path. A fixed finite score grid is a different problem.

[Lean proves the two assignments](Proof/Cycle.lean) and [the obstruction for every deterministic two-way choice on that cycle](Proof/Minimax.lean). For every rational p/q > 1/k it constructs an integer input with q × chosen total < p × other total. The upper argument uses the cycle representation with one score per author per assignment and rank defined by the number of people ahead. A full valid k-author page on these graphs induces exactly such a choice and order. The general lower bound is stated directly for the original pipeline. These are separate formal theorems, with the reduction explained here.

Thus the 1/M guarantee is sharp **uniformly** over pools and limits with M possible authors under the stated order condition. In particular at cap K, taking M = K makes 1/K the sharp worst-case fraction. This does not claim that every individual graph or every fixed pair M < K has that sharp bound. At K = 35, the [Rust replay](witness.rs) gives 1,000,000,561 / 34,999,999,405, or about **2.86%**. The inputs are constructed to be difficult. They give no estimate of typical loss on X.

### What changes when display order is free?

With two places, one half remains sharp. On the cycles above, allowing arbitrary order improves the best worst-case fraction to exactly **one half for every k ≥ 2**. [Lean proves both directions](Proof/Vote.lean) on integer scores.

Fix the order of authors. Each votes for the assignment giving them a higher score, with weight equal to that score. Break personal and aggregate ties consistently. The winner gets at least half the sum of all personal maxima. A switch that hurts an improving author would require that author to still prefer the old assignment after their increase. Their weight for that assignment could only have grown, so the switch is impossible.

For the upper bound put H on the first author's X tweet and the second author's Y tweet. All other scores start at zero. Raise the winning author's other tweet to H − 1. They must keep H, while the other assignment would earn 2H − 1. This works for any order and any number of additional zero-score authors on the cycle.

For arbitrary pools with K > 2 and unrestricted ordering, this leaves a general guarantee of 1/K and an upper bound of 1/2. The exact value in that setting is unresolved here. The voting argument uses exactly two possible assignments with the same authors on both sides.

## Reproduce the checks

Use Lean 4.34.0 via elan, Rust with edition 2024 support, Python 3, Node and a POSIX shell. No external Lean, Python or Node packages are required. From the extracted directory run

```sh
./verify.sh
```

For the proofs alone run

```sh
lake +leanprover/lean4:v4.34.0 build
lake +leanprover/lean4:v4.34.0 env lean Audit.lean
```

- [Audit.lean](Audit.lean) checks the named results for axioms. The verification script accepts only standard Lean axioms.
- [Compare.lean](Compare.lean), [compare.rs](compare.rs) and [demo.mjs](demo.mjs) compare ordered IDs from both selectors over every four-tweet integer profile from 0 to 8. All 6,561 profiles matched. Rust also checks 328,050 own-author comparisons including equality. The interactive logic was exercised on 1,240 cycle settings and with simulated controls. Browser layout was not checked.
- The [finite-grid experiment](experiments/README.md) independently synthesizes optimal worst-case policies for the fixed four IDs. Its simpler double-maximum rule is also [verified in Lean](Proof/Bonus.lean). For integer scores from 0 to n the best ratio on this graph is n/(2n − 1). The accompanying mathematical argument and Python certificates cover this separate question. The test suite checks caps 1 through 8.
- All score and policy results concern the stated mathematical models. The checks do not prove compiled Rust equivalent to Lean. No live X service, later reranking, score-dependent eligibility, change of candidate pool, user-response model or production distribution is covered.

See [NOTICE](NOTICE) for background and source credits.
