"""A combined rule, the three-tweet minimax rule and a comparison with Lean."""
from fractions import Fraction
from itertools import product
from optimizer import Tweet, Result, rank


def recommend(tweets, cap):
    """Integer standalone scores. See optimizer.py for the input conventions.

    The branch depends only on fixed metadata. We always protect visibility and
    first position. On distinct threads we also protect best displayed score.
    The bits field represents the selected set. The independent branch uses
    the marginal ordering directly to resolve ties.
    """
    pool = tuple(tweets)
    if len({t.thread for t in pool}) < len(pool):
        return rank(pool, cap)
    if type(cap) is not int or cap < 0:
        raise ValueError("cap must be a nonnegative integer")
    if len({t.id for t in pool}) != len(pool):
        raise ValueError("tweet IDs must be unique")
    if any(type(x) is not int or x < 0 for t in pool
           for x in (t.id, t.author, t.thread, t.score)):
        raise ValueError("use nonnegative integer IDs and scores")
    counts, candidates = {}, []
    for t in sorted(pool, key=lambda x: (-x.score, x.id)):
        j = counts.get(t.author, 0)
        counts[t.author] = j + 1
        factor = (1 + Fraction(3, 2**j)) / 4
        candidates.append((t.score * factor, t))
    candidates.sort(key=lambda pair: (-pair[0], -pair[1].score, pair[1].id))
    winner = tuple(t for _, t in candidates[:cap])
    bits = {i: 1 << j for j, i in enumerate(sorted((t.id for t in pool), reverse=True))}
    return Result(winner, sum((s for s, _ in candidates[:cap]), Fraction()),
                  sum(bits[t.id] for t in winner))


def protect_three(x, a, y):
    """Exactly two places. IDs 0 (your original) and 1 (Ada) share a thread.
    ID 2 (your other reply) is the only candidate on the other thread.
    Return ordered IDs. The repeat multiplier is 5/8. Your author goes first.
    """
    if any(type(v) is not int or v < 0 for v in (x,a,y)):
        raise ValueError("use nonnegative integers in common units")
    if 8*a*(a+x) <= 13*x*x:
        return (0,2) if x >= y else (2,0)
    return (2,1)


if __name__ == '__main__':
    # Two independent authors and then repeated authors with interleaved ties.
    for scores in product(range(3), repeat=5):
        pool = tuple(Tweet(i, a, i, v) for i,(a,v) in enumerate(zip((0,1,0,1,0),scores)))
        for k in range(6):
            out = recommend(pool, k)
            assert out.utility == rank(pool, k).utility
            print(','.join(str(t.id) for t in out.page))
    for x,a,y in product(range(10),repeat=3):
        print(','.join(map(str,protect_three(x,a,y))))
