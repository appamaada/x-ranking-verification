"""Brute-force comparison and author-improvement checks for optimizer.py."""

from dataclasses import replace
from fractions import Fraction
from itertools import combinations, product
from random import Random

from optimizer import Tweet, optimize, rank


def brute_value(page):
    """Compute each author's ranks afresh from the selected set."""
    total = Fraction()
    for a in {t.author for t in page}:
        scores = sorted((t.score for t in page if t.author == a), reverse=True)
        for j, score in enumerate(scores):
            total += score * (Fraction(1, 4) + Fraction(3, 4) / 2**j)
    return total


def check(pool, cap):
    """Enumerate all full-size pages, their exact keys and exclusion optima."""
    by_id = tuple(sorted(pool, key=lambda t: t.id))
    size = min(cap, len({t.thread for t in pool}))
    pages = []
    for page in combinations(by_id, size):
        if len({t.thread for t in page}) != size:
            continue
        # The tuple of membership booleans is an independent lexicographic
        # tie comparator. Earlier IDs win at the first differing membership.
        pages.append(((brute_value(page), tuple(t in page for t in by_id)), page))

    keys = {}
    for a in [None] + sorted({t.author for t in pool}):
        possible = [(key, p) for key, p in pages if all(t.author != a for t in p)]
        actual = optimize(pool, cap, exclude=a)
        if not possible:
            assert actual is None, (pool, cap, a, actual)
            keys[a] = ()
            continue
        key, expected = max(possible, key=lambda pair: pair[0])
        bits = int("".join(str(int(b)) for b in key[1]) or "0", 2)
        assert actual is not None and actual.page == expected, (pool, cap, a, actual, expected)
        assert actual.key == (key[0], bits), (pool, cap, a, actual, key)
        keys[a] = key
        if a is None:
            winner, winner_key = expected, actual.key

    authors = {t.author for t in winner}
    ordered = sorted(authors, key=lambda a: (keys[a], a))
    by_score = sorted(winner, key=lambda t: (-t.score, t.id))
    representatives = [next(t for t in by_score if t.author == a) for a in ordered]
    expected_order = tuple(representatives + [t for t in by_score if t not in representatives])
    actual = rank(pool, cap)
    assert actual.page == expected_order and actual.key == winner_key, (pool, cap, actual)
    assert rank(reversed(pool), cap) == actual, "input order affected a tie"
    return actual


def protected(old, new, author):
    before = [t.author for t in old.page]
    after = [t.author for t in new.page]
    assert new.key >= old.key
    if author in before:
        assert author in after and after.index(author) <= before.index(author), (old, new, author)


def grid():
    # A cycle with multiple matching choices, plus a two-by-two pool
    # containing competing posts from the same author on the same thread.
    shapes = [
        ((0, 0), (1, 0), (1, 1), (2, 1), (2, 2), (0, 2)),
        ((1, 0), (0, 1), (0, 0), (1, 1), (0, 0)),
    ]
    profiles = steps = 0
    for shape in shapes:
        n = len(shape)
        for cap in range(1, 1 + len({thread for _, thread in shape})):
            results = {}
            for scores in product(range(3), repeat=n):
                pool = tuple(Tweet(2 * (n - i), a, thread, scores[i])
                             for i, (a, thread) in enumerate(shape))
                results[scores] = check(pool, cap)
                profiles += 1
            # All single-coordinate +1 edges. By composition these cover
            # every componentwise improvement by one author on each grid.
            for scores, old in results.items():
                for i, (author, _) in enumerate(shape):
                    if scores[i] < 2:
                        up = scores[:i] + (scores[i] + 1,) + scores[i+1:]
                        protected(old, results[up], author)
                        steps += 1
    print(f"Exhaustive grids passed on {profiles} profiles and {steps} one-point improvements.")


def random_checks():
    r = Random(271828)
    for _ in range(500):
        n = r.randrange(1, 11)
        ids = r.sample(range(1, 999), n)
        pool = tuple(Tweet(i, r.randrange(4), r.randrange(6),
                           r.choice([0, 1, 1, 2, 3, 8, 10**30, 10**30 + 1])) for i in ids)
        cap = r.randrange(9)
        old = check(pool, cap)
        author = r.choice(pool).author
        up = tuple(replace(t, score=t.score + r.randrange(10)) if t.author == author else t
                   for t in pool)
        protected(old, check(up, cap), author)
    print("500 seeded pairs passed, including large integer scores and simultaneous changes.")


def examples():
    check((), 5)
    check((Tweet(2, 0, 0, 1),), 0)
    # Force exact discounts beyond machine precision and more than 64 tie bits.
    many = tuple(Tweet(i, 0, i, 1) for i in range(67))
    large = rank(many, 67)
    assert large.utility == brute_value(many) and large.bits == (1 << len(many)) - 1
    for bad_pool, cap in [([Tweet(1, 0, 0, 0)] * 2, 1), ([Tweet(1, 0, 0, -1)], 1),
                          ([Tweet(1, 0, 0, 1.5)], 1), ([], -1)]:
        try:
            rank(bad_pool, cap)
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")
    for score, value, ids in [(24, 71, [0, 2]), (36, 81, [2, 1]), (48, 93, [2, 1])]:
        pool = (Tweet(0, 0, 1, 56), Tweet(1, 1, 1, 45), Tweet(2, 0, 2, score))
        answer = check(pool, 2)
        assert [t.id for t in answer.page] == ids and answer.utility == value
        assert optimize(pool, 2, exclude=0) is None
        print(f"Reply {score} gives utility {value} and ordered tweet IDs {ids}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so assertions are enabled")
    examples()
    grid()
    random_checks()
