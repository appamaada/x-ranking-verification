# Can we always take the better feed?

[Try the seven tweets](Greatest-Upgrade.html) · [Read the central Lean proof](Proof/ThreeSorted.lean) · [Check the test log](verification.txt)

**No.** For three people and three threads, two ranking rules can each improve on Thread Choice everywhere without hurting any author's displayed score relative to that baseline. A rule that always matches the better of them would sometimes punish an author for improving a tweet.

There is also a positive result for **arbitrarily many authors and threads**. When all eligible authors fit exactly once, and no selected tweet ties another tweet from its own author, a safe upgrade must keep precisely the same set of tweets as Thread Choice.

## What was being generalized?

A candidate tweet has a stable ID, an author, a thread and a standalone score. Keep the candidate pool, eligibility, IDs, authors, threads and page cap fixed. The theoretical model uses exact rational scores. Relevance means the sum of those scores on the returned page.

1. Fill every feasible place up to the cap, with at most one tweet per thread. Maximize the number of different authors in **every prefix**.
2. When any subset of a single author's scores rises, that author, if previously shown, must remain visible. Neither their first returned position nor their best displayed score may worsen.
3. For an **upgrade**, also require at least the baseline's total on **every nonnegative score profile**.

A **greatest** upgrade must match or beat *every other upgrade* on *each input*. The [previous Best Pair theorem](Proof/OptimalPair.lean) establishes this for one fixed two-author, two-thread batch and ID convention. Here we test exactly that property for larger graphs. Maximizing a worst-case fraction or an average over some distribution is a different objective.

[Thread Choice](choice.rs) is the baseline. Represent each tweet by an edge between its author and thread. Determine the largest matching size that fits the cap. Walk tweets in descending score, breaking ties by lower ID. Keep a tweet if a matching of the target size still fits around all the choices so far. Display the representatives in that order. Fill any spare positions with the best available tweets on unused threads. In all counterexamples the matching itself fills the page.

## Seven tweets rule out a universal winner

There are three positions. IDs increase across each row and then down the table, skipping missing tweets. Only Sacha's Z score changes. In the source the authors A, B and C stand for Ada, Sacha and Ben respectively.

| Author | X | Y | Z |
|---|---:|---:|---:|
| Ada | 20 | 20 | — |
| Sacha | 10 | 0 | 1 → 4 |
| Ben | 9 | — | 2 |

U, V and W are the only assignments displaying all three authors in distinct threads. The values in each row identify the threads assigned to Ada, Sacha and Ben respectively.

| Assignment | Threads | Before | After | Rule on these inputs |
|---|---|---:|---:|---|
| U | X, Y, Z | 22 | 22 | Thread Choice |
| V | Y, X, Z | **32** | 32 | Rule A |
| W | Y, Z, X | 30 | **33** | Rule B |

Thread Choice takes Ada's lower-ID 20 in X. Moving Ada to Y frees X for either Sacha or Ben. **Sacha gets the 10 under V and the 1 → 4 under W.** Rule A keeps Sacha at 10 and second place. Rule B keeps Sacha third while the displayed score rises from 1 to 4. Each rule is safe across the change. Switching from A to B cuts the displayed score from 10 to 4 and moves Sacha from second to third.

The winners are unique as assignments. A completely different algorithm attaining 32 before and 33 after has to make exactly the same switch. Even if it could choose any order, the score drop would remain. The [incompatibility lemma](Proof/Three.lean) needs only two legal assignments and protection of Sacha's displayed score at those two inputs.

### The critical part of the proof

Two lucky assignments would prove very little. Both competitors must be safe over the entire input domain. [ThreeSorted.lean](Proof/ThreeSorted.lean) proves this for all rational inputs, including ties and changes between decision branches. Both rules sort by decreasing score and then ID. Both also give **each** author at least their baseline score at **every** input, which is stronger than preserving the total. Displayed rank is protected across an author's own improvements. It need not match the baseline rank.

Both rules follow Thread Choice unless Ada has two equal global maxima. In that case the baseline is U. Rule A chooses V if Sacha's X score is at least the Y score, and U otherwise. Rule B uses a threshold and a few comparisons to keep rank monotone even when Sacha and Ben change places. The full rule is in the demo under “How do we know both rules are safe?” and in [the runnable Rust code](three.rs). The number 5 is a design choice for this counterexample. These rules are witnesses for an existence proof.

For every K ≥ 3 we can append K − 3 forced tweets by new authors on fresh threads. They add the same amount to every feasible assignment. [The proof by hand](Extensions.md) explains why score ordering and both forms of protection survive. This means there is a bad pool at each such page size. It does not imply failure on every pool.

## Without personal ties, the baseline is forced

[The general theorem](Proof/General.lean) allows any finite graph of tweets, authors and threads. It assumes the baseline already fills the cap with one tweet per eligible author, and each selected score differs from the score of every other eligible tweet by the *same* author. Ties across different authors are allowed. The competitor must preserve coverage, never score below Thread Choice and protect each improving author's displayed score across all nonnegative profiles, including tied profiles.

**Every such rule selects exactly the baseline tweets on this input.** Permuting those tweets is allowed. Consequently there are no extra points to recover here without giving something up elsewhere. This result can hold even when the baseline total is far below the one-input optimum.

### Why the tweets are forced

1. Raising only the baseline's selected scores never changes its selected set. Its order may change.
2. At the original input, every different assignment hurts at least one author. The highest-priority differing tweet belongs to the baseline. Its author would get a strictly weaker alternative. The [stronger theorem](Proof/Rigidity.lean) can start directly from this loss condition.
3. Suppose another rule picks a different set. Its total cannot fall short, so someone must gain enough to cover the loss. Raise that winner's baseline tweet by a small fixed amount, keeping it below the better tweet they got. The rule cannot now return to the baseline, because that would punish the very author who improved. The original loss argument still applies to every competing set. Only baseline scores have risen.
4. There are finitely many original score gaps. Choose a positive step smaller than the smallest positive gap divided by the number of places. Some winner always gains more than this step. We could repeat forever, yet each step raises the baseline total by a fixed amount while every individual score stays below or equal to the original maximum. That is impossible.

This argument requires a policy defined on the full rational domain. A finite score grid need not have room for the perturbations. [Extensions.md](Extensions.md) gives a separate, unmechanized argument for more authors than slots with a full distinct-author matching and positive pairwise distinct scores. Neither result settles the case with repeated authors filling extra positions.

## What restores optimality on two independent groups?

A second, four-author construction uses two disjoint two-author, two-thread groups with four places. The first group's scores are (22, 22, 21, 1). The second has (10, 1 → 4, 9, 2). The first group can gain twenty points through a tie-break.

| Rule | Before | After |
|---|---:|---:|
| Thread Choice | 35 | 35 |
| Best Pair in each group | **55** | 55 |
| Conditional rule | 53 | **56** |

The conditional rule uses a different second-group assignment only when a gain in the first group covers the entire possible cost. [Lean checks](Proof/Preserve.lean) that this is safe even when the condition changes. Again [no greatest upgrade exists](Proof/Obstruction.lean).

Add one requirement. Each group's assignment must depend only on that group's scores. The final display order may depend on everything. Then **Best Pair within each group followed by a global score sort is greatest** on this graph. To see the key idea, set every other group's score to zero. A policy choosing independently must now match its own group's baseline, since no other group can cover a loss. Apply the original pair theorem to each side and add. See [Independent.lean](Proof/Independent.lean). The connected seven-tweet example has only one group, so independence alone cannot solve the unrestricted problem.

## Proof map and verification

| Claim | Lean name |
|---|---|
| Both sorted competitors satisfy the strong requirements | `Three.Sorted.upgrades` |
| The exact totals in the seven-tweet example | `Three.Sorted.totals` |
| No rule dominates them everywhere, even with arbitrary ordering | `Three.Sorted.no_greatest` |
| Independent choices restore optimality in the four-author model | `Four.independent_greatest` |
| Every different matching costs someone, given no personal ties | `Rigid.loser` |
| The baseline is forced under the loss condition | `Rigid.forced` |
| Original coverage and protection imply the no-ties conclusion | `Rigid.same_tweets` |

The common namespace is `ThreadChoice`. [Audit.lean](Audit.lean) lists the statements audited for axiom dependencies. [The log](verification.txt) records the results. Only the standard Lean axioms are permitted by the check.

Use Lean 4.34.0 via elan, Rust with edition 2024 support, Python 3, Node and a POSIX shell. No external Lean, Python or Node packages are required. From the extracted folder run

```sh
./verify.sh
```

For the proofs alone run

```sh
lake +leanprover/lean4:v4.34.0 build
lake +leanprover/lean4:v4.34.0 env lean Audit.lean
```

The Rust programs check three-author and four-author examples on finite grids. The seven-tweet tests include 587,264 profiles and 46,064,560 strict own-author changes per policy. The corresponding four-author tests run 419,785 profiles and 13,039,460 changes per policy. [Compare.lean](Compare.lean) checks ordered tweet IDs against Rust on 1,276 three-author and 384 four-author fixtures. The interactive demo was checked against the three-author outputs in Node with simulated controls. Browser layout was not verified.

The proofs concern an exact model. These differential tests do not prove compiled Rust equivalent to Lean. All data are synthetic. This experiment makes no claim about live X behavior or reader satisfaction. Later reranking, changing candidate pools and score-dependent eligibility are outside its scope. See [NOTICE](NOTICE) for background.
