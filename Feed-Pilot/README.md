# How often could a For You feed improve?

**The spacing test succeeded on 246 of 1,338 historical snapshots (18.4%). The full six-way opportunity rate is unknown.** This is an independent analysis of a public dataset. The original paper did not report these tests.

## Source and sample

Gauthier, Hodler, Widmer and Zhuravskaya, [The political effects of X’s feed algorithm](https://pmc.ncbi.nlm.nih.gov/articles/PMC13061628/), Nature (2026), [replication archive](https://doi.org/10.6084/m9.figshare.28033772). The study captured feeds from US participants in July to September **2023**. Participants could opt into using a Chrome extension to capture the first 100 posts in each tab in two survey waves.

We used only the algorithmic tab. In the released data preparation code, `05_build_newsfeed_data.py` maps For You to Algorithm and replaces each posting account with a consistent anonymous UserID. We interpret Row as capture order. It runs from 1 to 100 and has no duplicates within a participant, wave and tab. The public file does not label Row explicitly as a ranking field. There are 133,826 algorithmic records from 1,356 participant-wave snapshots. We require every row from 1 to the chosen cutoff. For the primary cutoff, 18 snapshots are excluded, leaving 915 distinct people and 1,338 snapshots. Some people contributed twice. Each qualifying snapshot gets one vote.

We chose 35 to match the modeled page size in the earlier experiment. The first 35 captured posts may span multiple server responses. The data do not establish which entries belong to an expanded conversation, a repost or a single server-side candidate. We treat captured rows as separate posts and UserID as the author. All results are conditional on these interpretations. No results estimate current traffic or reader satisfaction.

## Results

| Snapshot length | Complete snapshots | Adjacent author repeat | Could still improve all six | Earlier local swap | Boundary-preserving swap |
|---|---:|---:|---:|---:|---:|
| 3 | 1,351 | 93 | 48 | 0 | 0 |
| 10 | 1,345 | 186 | 160 | 8 | 18 |
| 35 | 1,338 | 395 | 389 | 95 | 246 |

The middle column headed “Could still improve all six” is an **upper bound**. The two swap columns count distinct tests with overlapping successes. Never add them together. The 35-row swap result was 151/751 in wave 1 and 95/587 in wave 2.

### Why 389 is an upper bound

Improving every group strictly requires an adjacent repeat to remove. It also requires an existing author's first post to move up without pushing any existing author down. Let D be the number of authors. If all D first appearances fill the first D positions, this is impossible. The author in position 1 must stay there, the author in position 2 then has to stay there, and so on. Only 389 of the 1,338 sequences clear both necessary tests. Anywhere from zero to 389 of these snapshots might admit the full change. We cannot infer the supply of eligible alternatives from displayed posts.

### What the two swaps prove

- The earlier local rule checks the conditions in the previously supplied Lean proof `Spacing.repair`. When A has already appeared, the end of B, B, A can be swapped to give B, A, B if the following author is absent or different from B and the preceding count condition holds. There are 116 such single moves in 95 snapshots. This rule treats the end of the window as the boundary.
- The second search tries a single exchange of two possibly nonadjacent repeat appearances. Both endpoint posts of the window stay in place. Neither moved post may cross another post of its own author. Every author's first position and within-author tweet order must remain identical. Adjacent repeats must decrease overall. At every prefix, distinct authors remain the same and neither the number of adjacent repeats, HHI nor the largest author share may increase. We count each passing snapshot once. The result is a constructive lower bound on spacing improvements allowed by those order-insensitive objectives in this row model. This separate Python search has been checked numerically, not verified in Lean.

Both moves keep the identical posts. Consequently any fixed sum over the selected tweets, the earlier order-independent diminishing-returns value, and each author's best displayed score are unchanged. No post scores are needed for that argument. Neither move guarantees individual rank scores, positional attention, preservation of contextual groupings or a change a real platform would allow. Neither improves author count or all six measures strictly.

## Reproduce

Download the original [Figshare ZIP, file 59841197](https://ndownloader.figshare.com/files/59841197). In Python with pandas 2.2.3 installed, pass the path to the archive. The scripts use the published file checksum and read five columns. Their outputs are aggregates only. The ZIP is not redistributed here.

```sh
python3 -B pilot.py /path/to/figshare.zip
python3 -B feeds.py /path/to/figshare.zip
```

Compare with [results.csv](results.csv) and [local.txt](local.txt). The additional 100-row results use a smaller complete sample. [Request for X](X-request.md) describes the separate experiment needed to answer the production question.
