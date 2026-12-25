"""Recompute the anonymized sample directly from post order, without Lean.

Run python3 -B replay.py > results.csv or python3 -B replay.py --check.
Positions are one-based. Each output row covers a maximal band with exactly
the same competitors. A blank upper bound means every larger integer cap.
"""
import csv
from dataclasses import dataclass
from io import StringIO
from itertools import permutations
from pathlib import Path
import sys

N = 105
REPEATS = {36: 34, 46: 1, 79: 35, 83: 1, 89: 26}
SLOTS = tuple(REPEATS)
POSTS = tuple(range(1, N + 1))
AUTHOR = {p: REPEATS.get(p, p) for p in POSTS}


def by_author(posts):
    """The values here are ordered original post IDs, not just author counts."""
    out = {}
    for post in posts:
        out.setdefault(AUTHOR[post], []).append(post)
    return out


def all_windows(posts):
    """For every left endpoint, extend the right endpoint one post at a time."""
    for left in range(N):
        counts = {}
        peak = squares = 0
        for right in range(left, N):
            author = AUTHOR[posts[right]]
            before = counts.get(author, 0)
            counts[author] = before + 1
            peak = max(peak, before + 1)
            squares += 2 * before + 1
            yield len(counts), peak, squares, right - left + 1


def dominates(windows, other):
    # Equal window lengths imply equal denominators for both concentration metrics.
    return all(a >= x and b <= y and c <= z
               for (a, b, c, _), (x, y, z, _) in zip(windows, other))


@dataclass
class Candidate:
    ids: tuple
    displacement: int
    windows: list
    safe: bool
    gain: int
    more_authors: int
    lower_peak: int
    lower_hhi: int
    min_between: int
    unique_35: int


def enumerate_plans():
    baseline = list(all_windows(POSTS))
    assert len(baseline) == N * (N + 1) // 2 == 5565
    assert len(set(AUTHOR.values())) == 100
    # The first tweet per author must occupy its original slot because we fix
    # first appearances and preserve tweet order within each author. These are
    # the 100 non-repeat slots. Only five remaining *posts* can be permuted.
    for ids in permutations(SLOTS):
        moved = dict(zip(SLOTS, ids))
        posts = tuple(moved.get(i, i) for i in POSTS)
        assert sorted(posts) == list(POSTS)
        if by_author(posts) != by_author(POSTS):
            continue
        assert all(posts[a - 1] == a for a in set(AUTHOR.values()))
        displacement = max(abs(pos - p) for pos, p in enumerate(posts, 1))
        ws = list(all_windows(posts))
        yield Candidate(
            ids, displacement, ws, dominates(ws, baseline),
            sum(w[0] - b[0] for w, b in zip(ws, baseline)),
            sum(w[0] > b[0] for w, b in zip(ws, baseline)),
            sum(w[1] < b[1] for w, b in zip(ws, baseline)),
            sum(w[2] < b[2] for w, b in zip(ws, baseline)),
            min(length - 2 for count, _, _, length in ws if count < length),
            sum(length == count == 35 for count, _, _, length in ws),
        )


def report():
    plans = list(enumerate_plans())
    assert len(plans) == 60 and sum(p.safe for p in plans) == 16
    limits = sorted({p.displacement for p in plans})
    out = StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow([
        'cap_from', 'cap_through', 'order_preserving', 'also_safe', 'max_move',
        *[f'old_post_at_{slot}' for slot in SLOTS],
        'total_distinct_gain', 'more_authors_windows', 'lower_max_share_windows',
        'lower_hhi_windows', 'min_intervening_posts', 'all_distinct_35_windows',
        'pointwise_greatest_all_metrics'
    ])
    for ix, cap in enumerate(limits):
        last = limits[ix + 1] - 1 if ix + 1 < len(limits) else ''
        allowed = [p for p in plans if p.displacement <= cap]
        safe = [p for p in allowed if p.safe]
        best = max(safe, key=lambda p: p.gain)
        # Compare with every order-preserving plan, even those which harm some
        # windows. This goes beyond a claim about a weighted sum or an average.
        greatest = all(dominates(best.windows, p.windows) for p in allowed)
        assert greatest and sum(p.gain == best.gain for p in allowed) == 1
        for metric in ('gain', 'more_authors', 'min_between', 'unique_35'):
            assert getattr(best, metric) == max(getattr(p, metric) for p in allowed)
        writer.writerow([
            cap, last, len(allowed), len(safe), best.displacement, *best.ids,
            best.gain, best.more_authors, best.lower_peak, best.lower_hhi,
            best.min_between, best.unique_35, greatest
        ])
    return out.getvalue()


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O so validation checks remain active.')
    if sys.argv[1:] == ['--check']:
        assert Path(__file__).with_name('results.csv').read_text() == report()
        print('Replay passed for all displacement budgets and all 5,565 windows.')
    elif len(sys.argv) == 1:
        sys.stdout.write(report())
    else:
        raise SystemExit('Usage: python3 -B replay.py [--check]')
