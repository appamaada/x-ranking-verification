# What does X want its For You feed to do?

**Evidence reviewed on December 25, 2026**  ·  [December 24 public source](https://github.com/xai-org/x-algorithm/tree/303c941ad2758d42e51c1224782d25782e9dcdb6)

The strongest reading of the evidence is that X wants to earn time readers will value over the long run. It predicts individual responses, adjusts the mix of posts and authors, and runs experiments to learn which changes work. X has explicitly described a goal of limiting consecutive posts from one author. It also measures how concentrated the selection is. The evidence supports several objectives at different stages. I found no public specification equating them to a single sum over the strongest displayed tweets.

## The most direct statement on author diversity

On April 10, 2025, X Corp. sent a signed response to the UK House of Commons Science, Innovation and Technology Committee. On [page 19](https://committees.parliament.uk/publications/52491/documents/291727/default/#page=19), under the discussion of ranking and subsequent heuristics, it states

> Author Diversity: Avoid too many consecutive posts from a single author.

This specifies a reader-facing problem. The same letter distinguishes positive engagement prediction, balancing followed and unfamiliar accounts, and providing context for replies. It describes an older ranking architecture. There is no specified maximum run length, monetary value for a point of diversity, or guarantee that an improving author will retain their place.

Consider the same four tweets ordered **A₁, B₁, B₂, A₂** or **A₁, B₁, A₂, B₂**. Both authors keep the same first positions. Their strongest displayed tweets and the total of our model are unchanged. For every prefix, even the number of authors and their concentration are identical. The first ordering has adjacent posts by B. The second avoids the repeat. This is a direct test of the distinction between spacing and concentration. The letter supplies a reason to care about spacing, without saying a run of two is always excessive.

## What the public implementation measures

The following links point to the exact December 24 source inspected. A measurement makes it possible to evaluate a change. It does not tell us how heavily an experiment weighs the measure or whether it must improve.

| Evidence | Implication |
|---|---|
| [Diversity measurement stages](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/response_diversity_stats_side_effect.rs#L19-L103) and [metrics](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/response_diversity_stats_side_effect.rs#L204-L305) | Records a comparison using pre-adjustment scores, the final score-sorted selection, the top three and the top ten. Measures unique authors, unique share, largest author share, sum of squared author shares (HHI) and normalized entropy. The default unbucketed sampling probability in this code is 5% when a receiver is present. |
| [Recent history](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/response_diversity_stats_side_effect.rs#L307-L363) | Author diversity is measured across the current selection and history in 3-, 10- and 30-minute windows. This uses original-author identities, while the per-response calculation uses candidate author IDs. |
| [Repeat flags](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/candidate_hydrators/tweet_type_metrics_hydrator.rs#L137-L201) and [pipeline placement](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L548-L610) | Distinguishes second and third-or-later appearances and large single-author shares. The flags can be computed before conversation filtering. They need not equal final screen exposure. |
| [Author distribution](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/author_served_metrics_side_effect.rs#L11-L93) and [topic novelty](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/side_effects/serendipity_stats_side_effect.rs#L178-L274) | The code can track popular authors, unexplored posts and topics absent from a reader’s engagement history. |
| [Content similarity](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/dpp.rs#L108-L184) and [before/after comparisons](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/dpp.rs#L203-L242) | The DPP reranker uses content embeddings. It measures similarity before and after reranking and, in a windowed mode, between neighboring posts. Two different authors can still be repetitive. [The mirrored defaults](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/params.rs#L350-L385) enable DPP and set the window to zero. |

## Three different kinds of evidence about value

**Public intent.** X’s [For You explanation](https://help.x.com/en/resources/recommender-systems/for-you-home-timeline-recommendations) emphasizes relevance, recency and a positive experience. Its [2023 risk report](https://transparency.x.com/content/dam/transparency-twitter/dsa/dsa-sra/dsa-sra-2023/TIUC-DSA-SRA-Report-2023.pdf#page=65) refers to unregretted minutes. In [a 2023 interview around 1:38:05](https://lexfridman.com/elon-musk-4-transcript/), Elon Musk described this as an aspiration. In [January 2025](https://www.socialmediatoday.com/news/x-formerly-twitter-flags-algorithm-update-entertainment/736502/) he acknowledged that negative content can increase time while undermining that goal. On [November 1, 2026](https://x.com/elonmusk/status/2116880652389728748) he emphasized the long term. The [archived post](https://elonmuskarchive.org/posts/2116880652389728748) quotes a visit-duration chart, which measures duration alone. The [2025](https://transparency.x.com/assets/dsa/2025-x-dsa-sra-summary-report.pdf) and [2026](https://transparency.x.com/assets/dsa/2026-x-dsa-sra-report.pdf) public risk summaries did not supply a formula for regret or the author tradeoff.

**Predictions and adjustments.** The [October updates](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/README.md#october-13th-2026) describe full reading and time spent. The [score comments](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L29-L55) explain that weights encode both intended importance and action frequency. A [five-minute future-time training target](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/phoenix/xrex/configs/xrecsys.py#L322-L341) has a corresponding [nonzero VM-ranker default of 0.000225](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/vm-ranker/params.rs#L90-L95). On the applicable path the scorer [subtracts the candidate mean](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L355-L369). A [separate home-mixer path](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/scorers/value_model.rs#L37-L54) gives this term zero weight. The candidate-pool mean matters for our assumptions. Changing one prediction can move other candidates’ scores. Our guarantees begin with fixed standalone scores for everyone else.

There is even a [page reward formula](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/phoenix/xrex/models/page_rl.py#L200-L262) in Phoenix. The [explicitly enabled configurations I located](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/phoenix/xrex/configs/xrecsys.py#L709-L735) are for immersive content. That is insufficient evidence to assign this formula to the main For You feed.

**Revealed priorities.** In [July 2026](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/docs/BIDIRECTIONAL_BOOST_CHANGE.md) X tested multiple boosts to the reply prediction for original posts from mutual follows. It expanded the 20 setting after favorable early results, then reduced it to 15 after more testing and reports that readers were missing World Cup discussion from outside their networks. This is unusually concrete evidence that discovery can temper a preference for familiar authors. Earlier [Twitter engineering](https://blog.x.com/en/engineering/using-deep-learning-at-scale-in-twitters-timelines) and [ranking documentation](https://github.com/twitter/the-algorithm-ml/blob/main/projects/home/recap/README.md) explain the distinction between predictive models and platform-level experiment outcomes. The [current repository](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/README.md#experiments-and-configuration) describes synchronized defaults and experiments, leaving uncertainty about any individual request.

## A counterexample using X's own measurements

Three places. Carlos has a 72 in one thread. In the next, your original 56 competes with Ada's reply 36. Your reply 45 is alone in the final thread. Scores include individual reply adjustments. Your reply started at 60 and takes your full author slot in the [pool-based scorer](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/xai-value-model/scoring.rs#L393-L426), leaving your original at 35. Ada beats it under the [conversation filter](https://github.com/xai-org/x-algorithm/blob/303c941ad2758d42e51c1224782d25782e9dcdb6/home-mixer/filters/dedup_conversation_filter.rs#L6-L49).

| Measure | X components | Our page optimizer |
|---|---:|---:|
| Returned authors | Carlos, you, Ada | Carlos, you, you |
| Modeled value | 153 | 156.125 |
| Different authors | 3 | 2 |
| Largest author's share | 33.3% | 66.7% |
| Concentration, sum of squared shares | 1/3 | 5/9 |
| Adjacent repeats | 0 | 1 |

Our total rises because 56 + 0.625 × 45 exceeds 45 + 36. The change loses an author and creates a consecutive repeat. Removing Carlos gives the two-place version, 81 versus 84.125. The numerical results are synthetic, verified with a controlled Rust replay of selected X components and our exact Python optimizer. No reader behavior was measured.

## Implication for the specification

Use X's measured outcomes as separate comparison criteria. Start with fixed membership, keep each author's first position and strongest displayed tweet, and look for orders that reduce adjacent repeats without worsening top-three or top-ten concentration. Report where this changes exposure to stronger tweets. The four-tweet ordering above shows that such changes exist. A test of reader benefit would still need evidence about attention, negative feedback and satisfaction.

The separate relative-drop proof answers a different question. If a replacement must match our modeled page value everywhere and guarantee visibility absolutely, even a promise that an author’s best tweet can fall no more than it does on X is impossible. A conservative fallback to X in difficult pools avoids introducing new failures, but inherits the old ones.

**Scope of the search.** I reviewed direct product explanations, interviews and archived posts, parliamentary evidence, regulatory reports, older and current source, experiment notes, feedback from repository users, and research on timeline ranking. I treated third-party proposals and reverse engineering as leads. The public record does not reveal the full experiment decision process, direct regret labels or a binding no-harm rule for authors.
