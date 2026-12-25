# Replay against X's published components

[Run log](replay.txt) · [Test cases](replay.rs) · [Source extraction](replay.sh) · [Joint selector](choice.rs) · [Earlier swap](patches/first-slot.patch)

## What changes

All three paths use the same synthetic posts. The viewer follows every author. The reply factor is 0.75. Every run supplies explicit visibility results. The video carousel is off and optional rerankers leave scores unchanged.

- **Published** uses X's scoring function with the fixture defaults, [top-50 selector](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/selectors/top_k_score_selector.rs#L8-L48), visibility, ancillary and ancestor-video filters, [one tweet per conversation](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/filters/dedup_conversation_filter.rs#L8-L49), then truncates to 35 posts.
- **Swap** runs the same sequence with our prior experimental first-slot patch to the scorer.
- **Choice** turns off author diversity in the scorer to get each tweet's standalone score. It runs the eligibility filters on the *whole supplied pool*, uses X's own conversation key, and passes the eligible options to the joint selector with the [35-post result size](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/params/config.rs#L18-L24). The experiment asserts that X's conversation filter then removes nothing and changes no positions. The selector's order is final. A tweet ID supplies the stable tie key for this prototype.

Each run of Choice also checks the [deferred adapter](DEFERRED.md) on the same fixtures, querying these filters for provisional winners in batches and requiring the identical ordered result.

The proposed path replaces the score-based shortlist. This assumes eligibility is available independently of a tweet's score. Evaluating visibility over more candidates may be expensive. A score-independent shortlist would narrow the guarantee to that shortlist.

## What passed

Each case is run twice. Cached mode supplies starting points directly. Prediction mode supplies just the probability of the reader replying, expressed as a percentage. A starting value of 8 in the example becomes a prediction of 0.08 and a fused score of 5 × 0.08 + 0.001 = 0.401.

| Case and measured outcome | Published | Swap | Choice |
|---|---|---|---|
| Your reply improves from 7.9 to 8.1. You have an original at 8 and Ada has a 7. Best returned rank | 1 → 2 | 1 → 1 | 1 → 1 |
| Replace Ada with 100 other authors. Best rank on the 35-post page | 1 → absent | 1 → 1 | 1 → 1 |
| Your reply is in one thread. Ada replies to your original in another. Authors in the first two | 2 | 1 | 2 |
| Your reply to Ada improves from 10 to 11. Ada still beats it. Best rank of your surviving original | 3 → 3 | 2 → 3 | 2 → 2 |
| 70 tweets from different authors and threads. The first 20 are ineligible. Returned tweets | 30 | 30 | 35 |

The two conversation examples also run with Ada's reply worth 8 instead of 7, and with the smaller increase from 10.6 to 10.7. The 70-tweet case checks the exact surviving IDs after eight visibility exclusions, six ancillary exclusions and six video exclusions. Every path respects all 20 exclusions.

### Why the shortlist and final order matter

**An early cut can erase the author.** In a pool of 51, Ada's 9, 48 other replies to Ada, and your reply to Ada occupy one thread. Your original worth 8 occupies the only other thread. Your reply improves from 7.5 to 8.25 after the individual discount. If X's top-50 selector runs on standalone scores first, the improved reply pushes your original out of consideration. One thread remains and Ada wins it, so you disappear. With all 51 eligible tweets available, you stay second. The early-cut variant is an intentionally flawed hybrid, separate from the published baseline.

**A later sort can undo diversity.** Your original scores 10, your reply scores 7.5 and Ada scores 7 in three separate threads. Choice returns your original, Ada, then your reply. Applying X's selector again to those standalone scores puts both your tweets first. These checks show why treating the returned order as final is part of the rule.

The log counts one comparison per scenario and input ordering, regardless of the number of rules evaluated. All orders were checked for 12 small scenarios, giving 144 comparisons. Forward and reverse orders were checked for six larger scenarios, giving 12 further comparisons. Only the first permutation is printed for each small scenario.

## Reproduce

Run from the extracted project with a POSIX shell, Git, tar, sed and Rust 1.88 or compatible. The script needs local repositories containing [Feldman's commit](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) and [X's commit](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d). Defaults are shown below.

```sh
./replay.sh "$HOME/x-formalize" "$HOME/x-formalize/vendor/x-algorithm"
```

The script exports the two Git objects to a temporary directory, applies the earlier patch only to the swap control and compiles with rustc. It makes no network requests and leaves both checkouts unchanged. It uses Feldman's scoring defaults and dependency stand-ins. Local service types replace unrelated infrastructure. Visibility actions are explicit fixtures, so this tests application of those actions without invoking live visibility services. The trial measures returned focal posts before conversation expansion, ad blending, modules or further reranking. It supplies evidence for the selected components on these inputs. It cannot establish production prevalence or equivalence of the compiled binary to a formal model.
