"""Aggregate-only pilot on the public Gauthier et al. replication data.

Run with Python 3 and pandas. Supply the original zipped dataset as the sole
argument (https://doi.org/10.6084/m9.figshare.28033772, file 59841197).
No extraction, survey answers, text or individual identifiers in the output.
Reads only the five columns needed to reconstruct the ordered author codes.
"""
import argparse
import hashlib
import io
from pathlib import Path
import zipfile

import pandas as pd

MEMBER = 'replication_folder_public_14112025/data/main_data_and_newsfeed_data.dta'
CHECKSUM = 'e488715f4e9d3156ebdc4fc24c89a80f'


def read_feeds(path):
    if hashlib.md5(Path(path).read_bytes()).hexdigest() != CHECKSUM:
        raise ValueError('This script expects the original Figshare archive 59841197.')
    with zipfile.ZipFile(path) as z:
        data = pd.read_stata(io.BytesIO(z.read(MEMBER)),
                            columns=['id', 'wave', 'TabSource', 'Row', 'UserID'],
                            convert_categoricals=False)
    rows = data.loc[data.TabSource == 'Algorithm']
    if rows.isna().any().any() or rows.duplicated(['id','wave','Row']).any():
        raise ValueError('Missing codes or duplicate row numbers.')
    if not rows.Row.between(1, 100).all():
        raise ValueError('Unexpected row index.')
    # The paper reports the first 100 posts in each tab. The replication
    # script 05_build_newsfeed_data.py recodes For You to Algorithm and
    # account handles to anonymous UserID codes. We interpret Row as rank.
    return {(who, wave): dict(zip(group.Row, group.UserID))
            for (who, wave), group in rows.groupby(['id','wave'])}


def spacing_moves(authors):
    # Spacing.repair in the Lean project, with zero-based position j for B2
    # in p B1 B2 A2 s. Positions refer to separate one-move possibilities.
    for j in range(1, len(authors) - 1):
        p = authors[:j-1]
        b, a = authors[j], authors[j+1]
        if (authors[j-1] == b and a != b and a in p
                and (j+2 == len(authors) or authors[j+2] != b)
                and p.count(a) <= p.count(b) + 1):
            yield j


def summarize(feeds, k):
    selected = [(who, [r[i] for i in range(1,k+1)]) for (who, _), r in feeds.items()
                if all(i in r for i in range(1,k+1))]
    n = len(selected)
    adjacent = edges = screen = swap = moves = 0
    for _, a in selected:
        run = sum(x == y for x,y in zip(a, a[1:]))
        edges += run
        adjacent += int(run > 0)
        # Necessary for strict gains in repeat count and first position.
        # If all first appearances occupy 1..D, where D is the author count,
        # no incumbent can move earlier without delaying another incumbent.
        last_first = max(a.index(x) + 1 for x in set(a))
        screen += int(run > 0 and last_first > len(set(a)))
        choices = list(spacing_moves(a))
        swap += int(bool(choices))
        moves += len(choices)
    return (k, n, len({u for u,_ in selected}), adjacent, edges, screen, swap, moves)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('zipfile', type=Path)
    feeds = read_feeds(parser.parse_args().zipfile)
    print('All For You rows, snapshots, participants')
    print(sum(len(r) for r in feeds.values()), len(feeds), len({u for u,_ in feeds}))
    print('k snapshots participants adjacent_snapshots adjacent_pairs '
          'passes_necessary_screen spacing_lean_snapshots spacing_lean_moves')
    for k in (3,10,35,100):
        print(*summarize(feeds, k))
    print('35-row results split by wave, in the same column order')
    for w in (1, 2):
        print(*summarize({key:r for key,r in feeds.items() if key[1]==w}, 35))
