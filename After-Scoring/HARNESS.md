# What survives one tweet per conversation?

[Run log](replay.txt) · [Rust experiment](replay.rs) · [Source extraction](replay.sh) · [First-slot patch](patches/first-slot.patch)

X’s [conversation filter](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/filters/dedup_conversation_filter.rs#L8-L49) keeps the highest-scoring candidate per conversation. Its key is the smallest ancestor tweet ID, falling back to the original tweet ID. On equal scores the first candidate wins. [Phoenix](https://github.com/xai-org/x-algorithm/blob/0045f531483f4797cfba9f326aa1faec5931761d/home-mixer/candidate_pipeline/phoenix_candidate_pipeline.rs#L529-L575) registers it after selection and visibility checks. It inherits the default enabled flag.

## Two counterexamples

**Author count.** Sacha writes an original worth 8 and a reply worth 9 in another conversation. Ada replies to his original, worth 7. Both scoring rules put two authors in the first two positions. The filter then chooses one of Sacha’s original and Ada’s reply.

| Rule | First two before filtering | First two after filtering |
| --- | --- | --- |
| Published | Sacha’s reply 6.75, Ada’s reply 5.25 | Sacha’s reply 6.75, Ada’s reply 5.25 |
| First-slot swap | Sacha’s original 8, Ada’s reply 5.25 | Sacha’s original 8, Sacha’s reply 4.21875 |

**Best surviving rank.** Keep the swap active. Ada’s tweet is worth 9, Sacha’s 8 and Bob’s 7. Sacha replies to Ada. Improving that reply from 10 to 11 gives it the leading slot and raises Sacha’s best score from 8 to 8.25. Ada still wins the conversation. Sacha’s remaining original drops from 8 to 5, behind Bob. His best rank stays second before filtering but falls from second to third afterwards.

## Reproduce offline

Use Git, a POSIX shell, tar, sed and Rust 1.88 or compatible. With [x-formalize](https://github.com/AsherFeldman1/x-formalize/tree/ed4238b3299c82c44b2d837b2315d9337d9e3ce1) at `~/x-formalize` and [X](https://github.com/xai-org/x-algorithm/tree/0045f531483f4797cfba9f326aa1faec5931761d) at `~/x-formalize/vendor/x-algorithm`, run

```sh
./replay.sh
```

Alternatively pass the two repository directories in that order. Both must contain the pinned commits listed in the log. The script exports them into temporary storage, patches a separate scorer copy, and runs an assertion-checked binary. It leaves both checkouts unchanged.

The harness exercises each example with two numerical variants and all input permutations. Each goes through cached base scores and then uncached predictions, where the numbers are percentages for the reader replying. That single prediction yields a starting score of 5 × probability + 0.001. Eight scenarios give 120 paired comparisons across the different candidate orders. All final scores within a run are distinct.

## Scope of the test

The script compiles X’s original and patched Rust scorers, top-50 selector and sorting function, visibility filters, conversation filter and original-ID helper from pinned source. It uses Feldman’s default weights and dependency stubs. The hash map uses the standard library and weight perturbation is disabled. Local types replace service infrastructure. All authors are followed, individual reply weight is 0.75, visibility allows every tweet and the video carousel is off. Ordinary visibility filters pass through, the ancestor-video filter is disabled, and no optional reranker intervenes.

These are controlled tests of the composed stages on synthetic inputs. They count candidate authors after conversation filtering. They do not measure exposure after thread expansion, later blending or live configuration. The examples refute an unconditional extension of the two scoring guarantees to this filter. They leave the original scorer-only proofs intact.
