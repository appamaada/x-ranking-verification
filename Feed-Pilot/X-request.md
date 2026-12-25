# Suggested request for the X recommendations team

Could you run a small offline test on a random sample of For You requests and share only aggregate counts?

We have a Lean-checked rule for improving six feed measures together. The rule only replaces a page if it increases standalone and repeat-adjusted relevance, increases author count, reduces author concentration and consecutive repeats, and improves the first position and best displayed tweet of at least one incumbent in each category without hurting any incumbent on either. A conservative variant also matches every rank’s original adjusted score exactly.

We would like to know how often this is possible on real candidate pools. No user identifiers, tweet text, model weights, raw candidate logs or changes to live feeds need to leave X.

## Minimum experiment

1. Sample For You requests independently of whether authors repeat. Keep zero-opportunity requests in the denominator. Report the date range, serving path, total sampled, analyzed and excluded by reason.
2. Within X, retain the eligible ordered shortlist just before [conversation deduplication](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L580-L600) and the original organic output for the same request. Preserve thread constraints, eligibility, the page size and any required grouping. Record the original adjusted scores at full precision, their order, each candidate’s standalone score after individual adjustments with the author discount omitted, and the applicable author discounts. Author, tweet and conversation labels only need to be unique within the request.
3. Compare counterfactual pages against the original under identical downstream restrictions. Keep different serving paths separate. If the experiment stops before final assembly, label results by that exact stage. An alternative that violates a required constraint does not count.
4. For a first pass, sort by standalone score, breaking ties by a fixed key, then greedily accept new authors on unused threads until the page is full. Reject short or failing proposals. This estimates the hit rate of that specific rule. A separate bounded search can discover other improvements. Report confirmed wins, certified impossibilities and unresolved cases separately. A failed heuristic does not certify impossibility.
5. For each search report how many requests pass all six criteria while preserving the original adjusted score **at every rank**. Separately report the counts at maximum losses of 0%, 0.001%, 0.01% and 0.1% of the **sum** of adjusted scores. For a nonpositive baseline total require no absolute decline. Retain the guards on standalone relevance per position and author count, HHI, largest share and repeat count at each prefix. Report median changes among wins alongside overall rates.

A useful preliminary result would be the fraction of all original pages with an adjacent repeat and at least one repeat before the last first appearance. This is a necessary condition for gains on every dimension and requires only ordered author codes.

The [reranking log](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/reranking_kafka_side_effect.rs#L29-L92) samples selected and non-selected candidates in the published snapshot. The [pipeline](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/candidate-pipeline/candidate_pipeline.rs#L145-L193) separates filtered candidates from these lists, so this log alone may omit competing tweets removed by the conversation filter.
