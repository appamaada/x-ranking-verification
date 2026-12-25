# Thread Choice

**Can making your reply better push your best surviving tweet down the page?** Yes, if a reply takes your best slot before the conversation filter removes it. Here is a rule that avoids that outcome and returns as many different authors as possible, one tweet per thread.

[Try the offline experiment](Thread-Choice.html) · [Read the Rust selector](choice.rs) · [Inspect the Lean theorems](Proof/Pipeline.lean) · [Replay X's published components](HARNESS.md)

## Two tweets fighting over the same thread

You tweet “I found a bug.” Ada replies “Can you show me?” You also reply in another thread. The reader follows both of you.

| Candidate | Conversation | Score after the individual reply discount |
|---|---|---:|
| Your original | A | 8 |
| Ada's reply | A | 5.25 |
| Your other reply | B | 6.75 |

There is room for two tweets and a limit of one per conversation. Taking your 8 means that both places go to you. Taking your 6.75 in B and Ada's 5.25 in A shows both authors. This is the only two-author solution. With just one place the rule takes the 8.

The previous swap gave your strongest tweet the first author slot and then removed duplicate conversations. It picked the 8 and left Ada out. [A Lean theorem](Proof/Examples.lean) shows why no rule can simultaneously guarantee the 8, both authors and one tweet per conversation on this input.

## What the rule optimizes

Each eligible tweet connects an author to a conversation. A matching is a set of tweets that share neither authors nor conversations.

1. Find the largest possible matching, up to the number of places on the page.
2. Consider tweets in descending standalone score, breaking ties by lower stable tweet ID. Keep a tweet if a matching of the target size still fits around all the choices so far.
3. Put those representatives first. Fill any spare places by score, using only threads that have yet to appear.
4. Preserve that order. The earlier visibility and conversation tests can be reapplied without changing a fully validated page.

This is a product choice. First maximize author count at every prefix, then favor the strongest individual tweets in order. **There is no lower bound on retained relevance relative to a score-only ranking.** A 100-point tweet in A can lose to two 0.1-point tweets if that is the only way to fit two authors in two threads. The selector maximizes neither total score nor a measured user benefit. That makes it useful as a reference for testing softer policies.

## What Lean checked

The executable specification takes a fixed candidate pool, author IDs, thread keys, stable IDs, standalone scores, eligibility decisions and a page limit. It models provisional selection, per-tweet validation, removal and refill, the final eligibility check, thread uniqueness and page truncation. Scores are exact rationals. A change to one author's scores may improve any number of their tweets, with all other scores and the other inputs fixed.

| Result | Theorem |
|---|---|
| Every tweet passes eligibility, at most one comes from each thread, and the page fills every feasible place. In the first k positions it has at least as many different authors as **any** valid competing page for every k. | [coverage](Proof/Pipeline.lean) |
| If an author was shown, improving their scores cannot remove them, worsen their first returned rank or lower their best returned standalone score. | [monotone](Proof/Pipeline.lean) |
| Every shorter prefix that contained that author still contains them after their scores improve. | [prefix_preserved](Proof/Pipeline.lean) |
| Removing any set of unselected tweets preserves the entire selected page. Checking only provisional winners yields the same ordered IDs as checking all candidates first. | [restrict_page and validated_eq](Proof/Deferred.lean) |
| The optional two-batch strategy yields the same page. | [two_eq](Proof/Bounded.lean) |

**Why the rank guarantee holds.** Compare the old and new sets of representatives. If a tweet enters, the highest-priority entrant must belong to the author whose scores improved. Otherwise that rival would already have beaten the old choice. The entrant outranks every departing representative at the new scores. Anyone still above the improving author's representative had to be above them before. A repeat from a spare thread cannot be stronger than its own representative, since swapping it in would have preserved the matching size and improved the selection.

**Why the diversity guarantee holds.** Pick the first appearance of each author in any competitor's first k places. Those tweets form a matching. It cannot exceed either k or the largest matching that fits on the page. Thread Choice reaches that bound at every prefix.

The proof covers reading a shorter prefix of a fixed result. Rerunning the optimizer with a different page limit can change the first tweet. Cap changes, new candidates, changes to other authors' scores, score-dependent eligibility, later reranking, conversation expansion and ads are outside the claim.

## What changed in the pipeline

On the [pinned X snapshot](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d), our control path scores, shortlists 50, filters and truncates to 35. The experimental path disables the repeat-author discount to obtain standalone scores, replaces the score-based shortlist with joint selection and uses X's conversation keys. It preserves the pre-existing eligibility rules in the tests. The final conversation filter has nothing left to remove.

The [Rust replay](replay.rs) compiles selected published X components with service stand-ins. It uses Asher Feldman's default scoring fixtures. No production service is queried. The old scorer and swap are controls. The experiment leaves both upstream checkouts unchanged.

| Experiment | First-slot swap | Thread Choice |
|---|---|---|
| Ada's reply and your original share a thread | 1 author in two places | 2 authors |
| Your reply to Ada improves from 10 to 11 | Your best rank slips from 2nd to 3rd | Your original stays 2nd |
| Original crossover with 100 other authors | 1st both times | 1st both times |
| 70 tweets, 20 early exclusions, limit 35 | 30 tweets | 35 tweets |

Two negative controls are crucial. A top-50 cutoff before the new selector can make an improving author disappear. A fresh score sort after selection can cut top-two diversity from two authors to one. The order and the full set of possible candidates matter. See [the replay notes](HARNESS.md).

### Eligibility without an upfront check of every tweet

Keep unchecked candidates provisional. Validate only the proposed winners. If any fail, remove them and recompute the entire page. Keep all intermediate results private. The policy requires a fixed decision per ID. The Rust adapter aborts on unknown, missing, contradictory or failed responses. This explicit failure policy is a prototype decision.

For 70 candidates and 35 places, the all-approved case needed 35 lookups. A deliberately difficult case needed 36 sequential requests. The [bounded alternative](deferred.rs) trades additional lookups for at most two requests. The [cost examples](DEFERRED.md) use synthetic data.

## Verification and limits

- [The Lean reference](Proof/Choices.lean) enumerates legal matchings. It is intentionally small-scale executable code. [Priority.lean](Proof/Priority.lean) proves that each choice has a feasible completion and wins at the first differing tweet. The theorems use only standard Lean axioms. The kernel also checked the concrete examples.
- [The Rust selector](choice.rs) uses bipartite augmenting paths. It computes a target matching size, then checks whether the remaining graph can complete each proposed choice. It uses linear auxiliary space in the input size and can require a feasibility search for every tweet. It assumes unique IDs and finite nonnegative scores. The low-level function asserts these preconditions. The external adapters return errors on invalid input.
- [An independent oracle](checks.rs) enumerates ordered, one-per-thread pages on small inputs. It compares all prefix author counts, then tweet priority. It matched Rust on 505,540 profile and limit combinations. The suite also checked 1,932,200 own-author score changes, including 1,410,763 where the author was initially represented. Tests marked “should panic” exercise invalid input intentionally.
- [The cross-language check](Compare.lean) compares returned tweet IDs with [Rust](compare.rs) on 4,096 deterministic fixtures of zero to six tweets, with and without visibility exclusions. Scores use integer eighths so the two number systems see identical values. Both adapters match the reference on those inputs.
- [The replay](replay.txt) covers 156 scenario and input-order comparisons against the pinned components. [The test log](verification.txt) includes the audit and numerical checks. The demo logic and buttons were checked in Node using a small DOM stand-in. Browser layout was not tested.

These checks do not prove equivalence of the optimized Rust or its compiled binary to the Lean program. Neither the upstream scores nor the visibility service are verified here. A fixed per-tweet eligibility decision is essential. If a visibility decision changes with the provisional page, or a score improvement changes retrieval, the hypotheses no longer hold. Later ads, modules or reordered results would need their own preservation argument.

## Reproduce

Open [Thread-Choice.html](Thread-Choice.html) locally to try the two examples. It has no network dependencies. For the proof and local checks use elan with Lean 4.34.0, Rust 1.88 or compatible, a POSIX shell and Node. From this directory run

```sh
./verify.sh
```

For only the Lean proofs, run

```sh
lake +leanprover/lean4:v4.34.0 build
lake +leanprover/lean4:v4.34.0 env lean Audit.lean
```

The optional X replay uses the [two pinned repositories](HARNESS.md). The default path is shown here.

```sh
./replay.sh "$HOME/x-formalize" "$HOME/x-formalize/vendor/x-algorithm"
```

[NOTICE](NOTICE) and [LICENSE](LICENSE) give the source credits and license terms.
