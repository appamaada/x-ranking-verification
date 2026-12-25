# Two extensions by hand

These arguments use the definitions and theorems in the Lean project. The extensions themselves have not been checked by Lean.

## Every page size K ≥ 3 admits a counterexample

Start with the three-author, seven-tweet example proved in [ThreeSorted](Proof/ThreeSorted.lean). Add K − 3 people. Each writes one tweet in a new private thread, with ID higher than the original seven IDs. Set the page size to K. All eligibility decisions are fixed.

Every maximally diverse page must use each new tweet exactly once, together with one of U, V or W from the original example. The extra tweets occur in every maximum matching, so they cannot affect which original assignment wins the first differing tweet in Thread Choice's lexicographic comparison.

Extend each competing rule by using its original choice on the seven tweets, including all the new tweets and sorting the result by score then ID.

* Total and individual score dominance are unchanged, since the same extra tweets appear everywhere.
* New authors can improve only their single tweet. They keep it, and raising its score cannot move it down the sorted list.
* An original author who improves cannot fall within the three-person order. Nor can more extra tweets precede them. Their displayed score cannot fall, and every new ID loses a tie against every original ID.
* Every prefix is maximally diverse because the full page shows K different authors.

Fix all extra scores at the same values in the two witness profiles. They contribute the same constant to every candidate total. Equalling the best total on both profiles would still require Sacha to fall from 10 to 4. Thus for **each** cap K ≥ 3 there exists a pool with no greatest safe upgrade. This is an existence statement about a bad pool at each size.

## More authors than positions, with positive distinct scores

This is a hand proof for another case of the no-ties theorem. A competing policy may choose different authors. We use a stronger score assumption here than in the machine-checked fixed-population theorem.

### Claim

Assume a finite pool, thread uniqueness, a page cap K and a feasible matching of K distinct authors in K different threads. Let a rule always return such a matching, never lower the total relative to Thread Choice, and preserve a shown author's presence and best displayed score when only that author's scores rise. These requirements hold on **all nonnegative rational profiles**, including ties and zeros.

At any starting input with **positive, pairwise distinct** scores, the rule must select the same set of tweets as Thread Choice. The displayed order can differ.

### Argument

The empty case is immediate. Write s for the original scores, X for the baseline matching, and t for a working score profile initially equal to s. Suppose the competing rule returns Y different from X. Choose a rational g > 0 so that Kg is smaller than every original score and every positive difference between original scores.

We will only raise scores on X and reduce other scores. This keeps X the baseline matching. In the first symmetric difference between X and any competing set, every original witness for X remains ahead of the same competing tweet. The graph and target size are fixed. We will also keep the scores on X different from the scores of every tweet outside X, and the competing set different from X.

**First operation.** If an author represented in X is absent from Y or gets a lower score in Y, and has a positive-scoring tweet outside X, set all that author's non-X scores to zero. The competing set cannot become X. Otherwise restoring those scores would constitute an improvement by the author followed by their disappearance or a strict score drop. This operation is possible at most K times, since no non-X score is ever raised. After any operation recompute Y.

**If the first operation is unavailable**, any author who changed tweets between X and Y either gains strictly or receives zero. This uses the maintained lack of cross-set ties between a tweet in X and a tweet outside X. Call the former authors winners. Call the authors absent from Y or paid zero after switching terminals. Everyone else keeps their tweet. Call authors present only in Y newcomers.

There must be at least one terminal. Otherwise there are no newcomers, and every changed author strictly improves. Then each departing X tweet is beaten by its own author's entering Y tweet, contradicting baseline priority.

We show how to account for every newcomer using a distinct terminal. For each newcomer start with their Y tweet.

1. Look up the X owner of that thread. If none exists, end the path at the unused thread.
2. An unchanged author cannot own this thread, since Y is thread-unique. If the owner is a terminal, end the path at this terminal.
3. Otherwise the owner is a winner. Follow that author's Y tweet and repeat.

These paths cannot merge or enter a cycle. Every encountered X owner has only one X thread and at most one incoming Y tweet there. The starting newcomer has no X tweet, so the path has no predecessor at its start. The paths thus use disjoint winners and disjoint terminal endpoints. There are exactly as many absent X authors as newcomers, and possibly further terminals who receive zero. Assign each path that ended at an unused thread a distinct remaining terminal.

For any one path, start with X and remove the X tweets of its interior winners and its terminal, including the assigned terminal if the path ended at an unused thread. Add the newcomer and the Y tweets of its interior winners. The new matching is feasible, has the same size, and uses distinct authors and threads. Any terminal Y tweet is irrelevant to this exchange.

At the **original** scores, every interior winner's added tweet outranked their own removed tweet. This follows because an X score has only gone up and any other score has only gone down. Thread Choice's lexicographic priority on s therefore requires the removed terminal tweet to outrank the newcomer. No other removed tweet could be first in the symmetric difference. Their original gap exceeds Kg. This gap can only widen at t. An unpaired terminal contributes a loss exceeding Kg on its own, since its original score exceeds Kg and its current contribution in Y is zero.

After pairing newcomers with terminals, the total deficit exceeds Kg. The competing total must still match or exceed the baseline, so some one of at most K winners must gain strictly more than g.

**Second operation.** Raise that winner's X tweet by a rational amount strictly larger than g and strictly smaller than their gain, avoiding the finite set of original tweet scores as the new value. This avoids all ties with unselected tweets, which have original scores or zero. The competing rule cannot revert to X because its displayed score for this improving author would then decrease.

Thus whenever the first operation is unavailable the second is possible. But the second increases the X total by more than g, and each new score is below the winner's current non-X score, hence at most the original maximum. It can only occur finitely often. Together the operations would permit an infinite sequence of steps even though each kind can occur only finitely many times. This contradiction proves the claim.

### Scope

The argument permits more eligible people than places, but still needs K distinct authors to fit. Spare places filled by repeat authors, later filtering and a restricted score domain require separate arguments. The proof uses arbitrarily fine rational changes and the ability to evaluate the policy at zero. It does not assert rigidity for a fixed finite grid or a production floating-point scorer.
