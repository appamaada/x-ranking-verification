# Checking eligibility in batches

The selector needs a fixed set of eligible tweets. It can often produce the same page without fetching a verdict for every tweet. [The deferred adapter](deferred.rs) first asks a trusted eligibility service about provisional winners. It never returns a provisional page. You can limit the number of sequential service calls to two, at the potential cost of checking more IDs.

## Procedure

1. Run [the joint selector](choice.rs) on the full candidate set, initially treating unchecked tweets as possible options.
2. Collect the IDs of provisional winners with no cached verdict. Send them together in numeric order. The service does not need the provisional ranking.
3. Save approvals for this request. Permanently remove denials. After any denial, recompute **the entire page**, since changing one thread's winner can change which tweets belong first.
4. Return only after every tweet on the selected page has explicit approval. A failed request, unresolved verdict, duplicate ID, missing answer or unexpected answer aborts the whole operation. No partial result is returned.

Both public functions accept the same arguments. They differ in what happens after a denial.

- **`select_deferred`** asks only about previously unchecked winners after every recomputation. This limits the number of IDs per batch to the page size.
- **`select_two_batches`** also recomputes after the first denial. If all new winners already passed, it returns immediately. Otherwise the second call requests **every remaining unchecked ID** in the pool. Any further denial requires only a third selection pass because every remaining ID is now approved. At most two calls and three selection passes are needed. The service must accept a potentially large second request. An error on any requested ID aborts the page, even if that tweet would ultimately have lost.

The callback must produce a fixed answer for each ID throughout this request. The score, author, conversation key and tie order must also stay fixed. A separate service that changes tweet scores or thread membership as it checks eligibility would require another analysis. No cached approval survives this request.

## Why this gives the same page

At every step, the remaining pool contains every eligible tweet. Any failed round eliminates at least one ineligible tweet. When the selected page passes, it is available in the fully eligible pool as well. If the fully eligible pool offered a better page, that page would already have been available in the larger pool. The fixed priority order also resolves ties identically. This reasoning requires a selector with the specified exact objective.

The algorithm queries each ID at most once. It makes at most one more selection pass than the number of denials. That final pass can return an empty page without another query.

## Cost examples

Each row counts individual verdicts and sequential batches, with a stub callback over fixed data. The 70-tweet examples have distinct authors, threads and descending scores. The 51-tweet example uses the two threads in the [shortlist test](HARNESS.md). Both reply scores gave the same result.

| Input | Places | Winners only, IDs / calls | Two-batch option, IDs / calls | Returned |
|---|---:|---:|---:|---:|
| 70 tweets, all approved | 35 | 35 / 1 | 35 / 1 | 35 |
| 70 tweets, first 20 denied | 35 | 55 / 2 | 70 / 2 | 35 |
| 70 tweets, first 34 approved, next 35 denied, last approved | 35 | 70 / 36 | 70 / 2 | 35 |
| 70 tweets, only last approved | 1 | 70 / 70 | 70 / 2 | 1 |
| 70 tweets, none approved | 35 | 70 / 2 | 70 / 2 | 0 |
| 51 tweets, two threads, all approved | 35 | 2 / 1 | 2 / 1 | 2 |

In the 36-call case the first pass fills 34 of 35 places with approved tweets. Every replacement for the last place is denied until the last tweet. The two-batch option handles those replacements together. When just the first 20 are denied, it checks 15 additional IDs for no reduction in calls. Both methods still need scores and author and conversation metadata for the whole candidate set. These are counts of callback invocations, not a network latency estimate or a bound on the number of requests made inside the service.

## Reproduce

[The tests](deferred_checks.rs) compared the exact sequence of tweet IDs with running the same selector on fully prevalidated input. The grid consists of 15 ways to group four tweets by author, 15 ways to group them by thread, 81 assignments of scores from 0, 1 and 2, all 16 eligibility subsets and five caps from 0 through 4. Both policies matched full validation on all **1,458,000 snapshots each**, giving 2,916,000 ordered page comparisons. Additional checks exercise reordered responses, malformed replies, an error after partial approval, cache use, empty inputs and the examples above.

From the project directory, with Rust 1.88 or compatible, run

```sh
tmp=$(mktemp -d)
rustc --edition 2024 -O --test deferred_checks.rs -o "$tmp/deferred"
"$tmp/deferred" --test-threads=1 --nocapture
```
