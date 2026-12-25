# Exactly how much score must a two-tweet page lose?

On scores in `{0, …, n}` with `n ≥ 1`, the best deterministic worst-case ratio in this model is **n / (2n − 1)**. The result holds both for score-sorted pages with the IDs below and for unrestricted display order. It concerns a fixed two-author, two-thread instance. It does not imply the same bound on larger graphs.

## Model

Each profile gives the standalone scores of four tweets in fixed ID order `(AX, AY, BX, BY)`. Each author has one tweet in each thread. Show two different authors and two different threads. The only possible pairs are **D** = AX + BY and **O** = AY + BX. In sorted mode larger scores come first and smaller IDs break ties.

Increasing one or both scores of an author while holding the other author's scores fixed must never lower that author's displayed score or move them down. Measure the sum of the two scores divided by the best sum of any admissible pair at the same profile. A zero denominator counts as ratio one. The benchmark can choose independently at each profile. The policy must respect monotonicity across profiles.

| Score cap | Profiles | Best sorted | Best unrestricted | Thread Choice with these IDs |
|---:|---:|---:|---:|---:|
| 1 | 16 | 1 | 1 | 1/2 |
| 2 | 81 | 2/3 | 2/3 | 1/2 |
| 3 | 256 | 3/5 | 3/5 | 1/2 |
| 4 | 625 | 4/7 | 4/7 | 1/2 |
| 8 | 6,561 | 8/15 | 8/15 | 1/2 |

## Proof for every positive integer cap

**Upper bound.** Start at `(0, n, 0, n)`. Someone wins thread Y with score n. Raise just that author's X tweet to n − 1. They must keep Y because their displayed score cannot fall. The page still earns n, but switching both authors to the other thread earns 2n − 1. This argument uses only score monotonicity and works for any display order. At n = 1 the bound is simply one.

**Achieving the bound.** If a pair contains two global maxima, choose it, preferring D if both qualify. Otherwise pick the pair containing the highest-scoring tweet, breaking ties by smallest ID. Sort the chosen pair by score and then ID.

* If the global maximum rises, the improving author now takes first place at that maximum.
* If the maximum stays fixed and the new pair has two maxima, the improving author's score cannot drop. Only B could lose rank because A wins score ties. If B had previously been first, A had no tweet at the global maximum, as either branch of the rule would have put A first. Improving only B cannot create a pair of maxima in that case.
* Otherwise, with the maximum fixed, a prior pair of maxima would still be available. So both snapshots use the single highest tweet to decide. If that tweet stays the same, the pair stays fixed. If it changes, the new winning tweet belongs to the improving author, who is now first with the maximum score.

At global maximum m > 0, the rule earns at least m. Either it is optimal or the benchmark earns at most 2m − 1. Thus the ratio is at least m / (2m − 1) ≥ n / (2n − 1). In contrast, the original fixed-ID Thread Choice rule takes D at `(n, n, n, 0)`, earning n against 2n. It always includes a maximum here, so one half is tight for that rule. As n grows the optimum approaches one half. No deterministic rule can promise a strictly larger uniform constant on unrestricted nonnegative real scores, even on this graph.

## Reproduce with standard Python 3

Run these commands from this directory. The first two send an exact policy table and upper-bound witness to a separate checker. Omit the pipe to inspect the JSON.

```sh
python3 synthesize.py 4 | python3 verify.py
python3 synthesize.py 4 --free | python3 verify.py
python3 -B test_synthesis.py
```

The solver uses one Boolean per profile, true for D. A unit increase at one tweet cannot break either guarantee when the pair stays fixed. Each forbidden switch therefore gives an implication between two Booleans, reversing the arrow for a forbidden O-to-D switch. Unit increases suffice by transitivity. For unrestricted order, only score constraints are needed because placing A first everywhere makes both ranks constant.

Let d(q) and o(q) be the two ratios at q, and L(q) the smallest o(p) among profiles p that can reach q, including q itself. Any policy gets at most max(L(q), d(q)) in the worst case. At a minimizing ancestor p it either chooses O or forces D at q. Let t be the minimum of these bounds over q. Choose D exactly where L(q) < t. This choice propagates along every implication. At D profiles d(q) ≥ t, and elsewhere o(q) ≥ L(q) ≥ t.

The verifier checks every componentwise own-author improvement directly, independently of the implication graph. It also checks a path proving that any strictly higher target would force contradictory choices. Tests cover caps 1 through 8 in both modes, the two explicit rules and rejection of invalid certificates. These are Python checks and a mathematical argument. They do not verify compilation or the Rust implementation.
