"""Exact reference selector for the displayed-page model. Python 3.9+.

A page contains min(cap, number of threads) tweets, one per thread.
Input scores are nonnegative integers after individual adjustments. Scale
rational inputs by a shared denominator first. The contribution of a tweet
with j stronger selected tweets by its author is score * (1 + 3 / 2**j) / 4.
Display order has no effect on utility.

Optimize one matching, then one per winning author with that author excluded.
This is a research implementation. The Lean proofs concern the mathematical
policy. The flow solver is tested separately against exhaustive search.
"""

from dataclasses import dataclass
from fractions import Fraction
from typing import Iterable, Optional, Tuple


@dataclass(frozen=True)
class Tweet:
    id: int
    author: int
    thread: int
    score: int


@dataclass(frozen=True)
class Result:
    page: Tuple[Tweet, ...]
    utility: Fraction
    bits: int

    @property
    def key(self):
        return self.utility, self.bits


@dataclass
class _Arc:
    to: int
    reverse: int
    cost: int
    available: bool


def _add(graph, a, b, cost=0):
    """Residual pair for a single unit of capacity."""
    fwd = _Arc(b, len(graph[b]), cost, True)
    rev = _Arc(a, len(graph[a]), -cost, False)
    graph[a].append(fwd)
    graph[b].append(rev)
    return fwd


def _augment(graph, source, sink):
    """Send one unit along a cheapest residual path using Bellman-Ford."""
    n = len(graph)
    dist, parent = [None] * n, [None] * n
    dist[source] = 0
    # The previous flow is minimum-cost for its size, so there is no
    # negative residual cycle. Reverse arcs let us revise earlier matches.
    for _ in range(n - 1):
        changed = False
        for u, edges in enumerate(graph):
            if dist[u] is None:
                continue
            for arc in edges:
                if arc.available:
                    v, cost = arc.to, dist[u] + arc.cost
                    if dist[v] is None or cost < dist[v]:
                        dist[v], parent[v] = cost, (u, arc)
                        changed = True
        if not changed:
            break
    if dist[sink] is None:
        raise RuntimeError("no augmenting path despite enough distinct threads")
    v = sink
    while v != source:
        u, arc = parent[v]
        arc.available = False
        graph[v][arc.reverse].available = True
        v = u
    return dist[sink]


def optimize(tweets: Iterable[Tweet], cap: int, *, exclude: Optional[int] = None
             ) -> Optional[Result]:
    """Maximize (utility, bitset) and return the winning set in ID order.

    If an exclusion makes the original page size impossible, return None.
    Bit positions are based on the full pool, even when excluding an author.
    Earlier IDs get higher bits. Equivalently, the lower page ID wins when
    page ID is (2**pool_size - 1) - bitset.
    """
    if type(cap) is not int or cap < 0:
        raise ValueError("cap must be a nonnegative integer")
    pool = tuple(tweets)
    for t in pool:
        if any(type(x) is not int or x < 0 for x in (t.id, t.author, t.thread, t.score)):
            raise ValueError("IDs and scores must be nonnegative integers")
    if len({t.id for t in pool}) != len(pool):
        raise ValueError("tweet IDs must be unique")
    k = min(cap, len({t.thread for t in pool}))
    if not k:
        return Result((), Fraction(0), 0)

    bit = {i: 1 << j for j, i in enumerate(sorted((t.id for t in pool), reverse=True))}
    base = 1 << len(pool)
    candidates = [t for t in pool if t.author != exclude]
    threads = sorted({t.thread for t in candidates})
    if len(threads) < k:
        return None

    # Only one tweet from an (author, thread) pair can appear. Every
    # multiplier is positive, so retain the best score and then lowest ID.
    by_author = {}
    for t in candidates:
        row = by_author.setdefault(t.author, {})
        old = row.get(t.thread)
        if old is None or (t.score, -t.id) > (old.score, -old.id):
            row[t.thread] = t

    # Source -> (author, slot) -> thread -> sink. A fixed selected set is
    # valued maximally by filling the first slots in descending score order
    # for each author (exchange any inversion). This reproduces the displayed
    # utility even when the strongest eligible tweet of an author is absent.
    source, sink = 0, 1
    thread_vertex = {thread: j + 2 for j, thread in enumerate(threads)}
    graph = [[] for _ in range(2 + len(threads))]
    for v in thread_vertex.values():
        _add(graph, v, sink)
    scale = 1 << (k - 1)
    denominator = 4 * scale
    matches = []
    for row in by_author.values():
        for j in range(min(k, len(row))):
            slot = len(graph)
            graph.append([])
            _add(graph, source, slot)
            weight = scale + 3 * (scale >> j)
            for t in row.values():
                # No tweet can occur twice, so the sum of all tie bits
                # is strictly less than one unit of scaled utility.
                gain = t.score * weight * base + bit[t.id]
                arc = _add(graph, slot, thread_vertex[t.thread], -gain)
                matches.append((arc, t))
    gain = -sum(_augment(graph, source, sink) for _ in range(k))
    value, bits = divmod(gain, base)
    chosen = sorted((t for arc, t in matches if not arc.available), key=lambda t: t.id)
    return Result(tuple(chosen), Fraction(value, denominator), bits)


def rank(tweets: Iterable[Tweet], cap: int) -> Result:
    """Order the winning set to protect visibility and first position.

    An author's priority is the best key achievable without them. An
    impossible exclusion comes first, then lower keys, then lower author
    IDs. Give each author their strongest selected tweet as representative.
    Append remaining tweets by descending standalone score, then ID.
    """
    pool = tuple(tweets)
    winner = optimize(pool, cap)
    if winner is None:
        raise RuntimeError("unrestricted selection should be feasible")
    representatives, extras = {}, []
    for t in sorted(winner.page, key=lambda x: (-x.score, x.id)):
        if t.author in representatives:
            extras.append(t)
        else:
            representatives[t.author] = t

    def priority(a):
        other = optimize(pool, cap, exclude=a)
        return (0, a) if other is None else (1, other.utility, other.bits, a)

    first = tuple(representatives[a] for a in sorted(representatives, key=priority))
    return Result(first + tuple(extras), winner.utility, winner.bits)


def example():
    for reply in (24, 36, 48):
        pool = (Tweet(0, 0, 1, 56), Tweet(1, 1, 1, 45), Tweet(2, 0, 2, reply))
        result = rank(pool, 2)
        names = ("Sacha", "Ada")
        shown = ", ".join(f"{names[t.author]} {t.score}" for t in result.page)
        print(f"reply {reply}   utility {result.utility}   {shown}")


if __name__ == "__main__":
    example()
