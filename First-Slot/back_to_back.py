"""Can the first-slot swap put more tweets by one author back to back?

Run python3 back_to_back.py. No packages needed. All feeds are synthetic.
Scores are exact integers, scaled by 4 * 2**60 to clear every denominator.
"""
import random

ORIGINAL, REPLY = 4, 3  # Individual multipliers 1 and 3/4, times 4.


def factor(k):
    """1/4 + 3/4 * (1/2)**k, times 2**60. Exact for k up to 58."""
    return 2**58 + 3 * 2**(58 - k)


def score(feed, swap):
    """feed lists (author, starting score, multiplier) in input order."""
    slot, count = [0] * len(feed), {}
    for i in sorted(range(len(feed)), key=lambda i: -feed[i][1]):
        slot[i] = count.get(feed[i][0], 0)
        count[feed[i][0]] = slot[i] + 1
    if swap:
        for author in count:
            own = sorted((i for i, t in enumerate(feed) if t[0] == author),
                         key=lambda i: slot[i])
            # max keeps the leader on a tie, so only a strict win swaps.
            best = max(own, key=lambda i: feed[i][1] * feed[i][2])
            slot[own[0]], slot[best] = slot[best], slot[own[0]]
    return [s * m * factor(k) for (_, s, m), k in zip(feed, slot)]


def ranked(feed, scores):
    order = sorted(range(len(feed)), key=lambda i: (-scores[i], i))
    return [feed[i][0] for i in order]


def repeats(authors):
    return sum(a == b for a, b in zip(authors, authors[1:]))


def example():
    feed = [('C', 30, REPLY), ('C', 34, ORIGINAL), ('C', 38, REPLY),
            ('B', 19, ORIGINAL), ('A', 33, REPLY)]
    old, new = score(feed, False), score(feed, True)
    assert [x / 2**62 for x in old] == [9.84375, 21.25, 28.5, 19, 24.75]
    assert [x / 2**62 for x in new] == [9.84375, 34, 17.8125, 19, 24.75]
    before, after = ''.join(ranked(feed, old)), ''.join(ranked(feed, new))
    assert (before, after) == ('CACBC', 'CABCC')
    print(f'Five tweets. X {before}, swap {after}')


def sample(n=200_000, seed=3, authors=4, sizes=(3, 12)):
    rng = random.Random(seed)
    changed = more = fewer = by_one = 0
    for _ in range(n):
        feed = [(rng.randint(0, authors - 1), rng.randint(1, 400), rng.choice((ORIGINAL, REPLY)))
                for _ in range(rng.randint(*sizes))]
        old, new = score(feed, False), score(feed, True)
        if old == new:
            continue
        changed += 1
        a, b = ranked(feed, old), ranked(feed, new)
        more += repeats(b) > repeats(a)
        fewer += repeats(b) < repeats(a)
        by_one += repeats(b) == repeats(a) + 1
        assert all(len(set(b[:k])) >= len(set(a[:k])) for k in range(len(feed) + 1))
    print(f'{n} random feeds of {sizes[0]} to {sizes[1]} tweets by {authors} authors, '
          f'{changed} changed by the swap')
    print(f'Back-to-back repeats rose in {more} ({more/changed:.1%}) '
          f'and fell in {fewer} ({fewer/changed:.1%}). '
          f'{by_one/more:.0%} of the rises were by one pair')


if __name__ == '__main__':
    example()
    sample()
    sample(30_000, 1, 15, (30, 50))
