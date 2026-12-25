# The change we proposed to X

[Pull request #310](https://github.com/xai-org/x-algorithm/pull/310), opened on 25 December 2026, adds our fix to X’s scorer. It’s off until X turns on a new setting, `rust_home_mixer_author_diversity_exempt_best_post`. [The patch](exempt-best-post.patch) is 49 lines of code and one test.

The rule is the one in [First Slot](../First-Slot/README.md). Once X has assigned its repetition penalties, we compare each author’s tweets with every other adjustment included. If another tweet beats the exempt one, the two swap repetition penalties. Nothing else changes.

It differs from [our earlier patch](../First-Slot/patches/first-slot.patch) in two ways.

| | Earlier patch | Pull request |
|---|---|---|
| When it runs | Always | Only with the new setting on |
| If a score is infinite or not a number | Leaves the whole feed as X scored it | Still fixes authors whose scores are finite |

## Check the numbers

You need Git, tar, Rust with edition 2024 and a checkout of X’s repository containing the 24 December 2026 commit.

```sh
git clone https://github.com/xai-org/x-algorithm
sh Pull-Request/check.sh x-algorithm
```

[The script](check.sh) compiles X’s published scorer, the pull request and our earlier patch side by side. It runs X’s unit tests, then [compares the three](check.rs) on the examples in our main README and on random synthetic feeds. The output must match [results.txt](results.txt).

- **Switch off.** Every score matches X’s bit for bit in 2 million feeds, including unusual settings and scores that aren’t numbers.
- **Switch on.** Every score matches our earlier patch bit for bit in 2 million feeds.
- **Main For You feed.** We improved one tweet in each of 2 million feeds. X lowered the author’s best score 38,054 times, by up to 25%. With the switch on it never fell. No cutoff had fewer authors or a lower total score.
- **Topic feeds.** The largest loss on X was 37.5%. With the switch on there were none.
- **Without the cut on replies and reposts.** We turned off X’s penalty for replies and reposts from accounts the reader follows. No author’s best score fell, with or without our fix.

## What this doesn’t show

The public repository can’t build `vm-ranker`, where the new setting is read. We haven’t tested that file against X’s real configuration library. Random feeds say nothing about how often the swap would happen on real ones.
