# Can we repeat the result across 100 For You sessions?

**The personal study needs an authorized source of ranked feeds.** This directory contains an offline importer, a folder watcher and an analysis of older public data. It has no connection to an X account. The [request for X](Request.md) asks for only the information the study needs.

## What counts as a win?

Our [original 105-post example](../Rolling-Windows/README.md) had two useful properties. More windows showed distinct authors, and the closest repeat went from one intervening tweet to eleven. On another feed, those improvements can come apart. We test them separately.

1. **Spacing.** Can we increase the fewest posts separating any two appearances of the same author? This is the primary question at a ten-place limit.
2. **Windows.** Can we show more authors in at least one contiguous stretch? How many stretches can we improve?

Both tests keep exactly the same posts, fix each author’s first position and preserve their own post order. In each of the 5,565 windows, the number of authors must stay level or rise. The largest author share and the sum of squared author shares must stay level or fall. Each post can move at most 1, 2, 5, 10 or 20 places, depending on the run. The two tests can return different orders.

## Which feeds count?

Use the first 100 qualifying For You sessions from one account starting December 26, 2026 UTC. This cutoff separates prospective data from the pilot. Use separate runs for historical personal exports and public data. A session starts at a fresh ranked feed opening or refresh. Scrolling and pagination continue the session. Take the first 105 organic post rows in order. Exclude ads, non-post modules and embedded quotes. Count the author of the outer post. Preserve separate posts from the same author, including consecutive ones.

Record incomplete sessions and skip them. Keep every complete session in sequence, even if it has no repeats, no improvement or an unresolved search. Two sessions can have identical author patterns. Report results per session. Windows overlap, sessions can share tweets, and longer reading sessions can differ from shorter ones. Neither a platform-wide rate nor an effect on reader satisfaction follows from one account.

## Run locally

Use an authorized export in a dedicated directory outside the repository. No sign-in, tokens or passwords are needed. The input format is a proposed exchange format. X has not confirmed that it supplies these fields. A reverse-chronological timeline or an unranked list of impressions cannot substitute for them.

Each CSV needs this header and one row per organic post. These three example rows have two authors.

```csv
snapshot,started_utc,feed,rank,author
s1,2026-12-26T08:30:00Z,for_you,1,a
s1,2026-12-26T08:30:00Z,for_you,2,b
s1,2026-12-26T08:30:00Z,for_you,3,a
```

Use a stable opaque session code across overlapping exports, a unique UTC start time for each session, and consistent anonymous author codes within a session. Use one-based ranks, without restarting at page breaks. Check the source’s session and display-order semantics before importing. The program cannot infer those from the numbers.

From this directory with Python 3.9+ and Rust 1.88 available, run the tests and select one input mode.

```sh
python3 -B test_study.py
python3 -B study.py /path/to/authorized.csv
python3 -B study.py /path/to/complete-exports --watch
python3 -B study.py /path/to/earlier-sessions.csv --retrospective
```

The watcher reads completed CSVs once a minute while running. Keep all files in place and add new exports in time order, renaming them to `.csv` only after copying finishes. It reports progress, runs once at 100 complete sessions and exits. Restarting rechecks the folder. A one-off import with too few sessions exits with status 2. Retrospective mode takes the most recent 100 complete sessions in the supplied export.

The importer ignores identical duplicate rows, rejects contradictory records and requires every rank from 1 to 105. It replaces author codes with the first position of that author in each session. Only those numbers reach the solver. Output contains aggregate statistics only. Original files stay under the account holder’s control.

## Historical check on a separate dataset

We ran the same rules on all **1,325 complete 100-post snapshots from 907 people in 2023** in the [public replication archive](https://doi.org/10.6084/m9.figshare.28033772). Each has 5,050 windows. The [original pilot](../Feed-Pilot/README.md) documents how we interpret row order and account codes.

| Limit per post | Better minimum gap | Gap unresolved | More authors in at least one window | Window gain unresolved |
|---:|---:|---:|---:|---:|
| 1 | 155 | 0 | 1,138 | 0 |
| 2 | 248 | 4 | 1,233 | 0 |
| 5 | 412 | 51 | 1,300 | 0 |
| **10** | **529** | **133** | **1,309** | **0** |
| 20 | 622 | 252 | 1,312 | 1 |

At ten places, **529 feeds (39.9%)** had a confirmed increase in the minimum gap. For 663 feeds the search ruled one out. The remaining 133 put the possible fraction between 39.9% and 50.0%. This range reflects unfinished searches. It is not a statistical confidence interval. Among the 529 improvements, the median increase was two intervening posts.

The window test is easier to pass. It succeeded on 1,309 feeds (98.8%). A gain can be a single extra author in a single long window. The extent to which any of these changes would preserve relevance, attention or thread context is unknown.

### How to check these counts

[The Rust search](search.rs) tries up to 50,000 placements per cap per feed. It carries successful orders forward to larger caps. When needed it spends up to another 50,000 placements testing whether a strictly larger minimum gap is possible. It ranks solutions by gain then gap for the window test, and gap then gain for spacing, breaking remaining ties by moving fewer posts. All-unique feeds have no possible spacing gain.

[Python](study.py) independently checks the returned orders, counts every window directly and rejects violations. A feasible improvement counts even if the optimization stops early. A search that stops without an answer remains unresolved. Reported gains are achieved values and can underestimate the optimum. These programs have regression tests against the Lean-checked pilot and brute-force tests on small feeds. The general Rust search and data import have no Lean equivalence proof.

With pandas 2.2.3 installed, pass the [original ZIP](https://ndownloader.figshare.com/files/59841197) to reproduce the table. The reader checks the archive checksum.

```sh
python3 -B study.py /path/to/figshare.zip --historical
```
