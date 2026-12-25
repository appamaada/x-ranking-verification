#!/usr/bin/env python3
"""Optimize a deterministic two-author, two-thread rule on a finite score grid."""
import argparse
import json
from collections import deque
from fractions import Fraction
from itertools import product

D = (0, 3)  # AX, BY in author order
O = (1, 2)  # AY, BX in author order


def ratios(p):
    d, o = p[0] + p[3], p[1] + p[2]
    best = max(d, o)
    return (Fraction(d, best), Fraction(o, best)) if best else (Fraction(1), Fraction(1))


def outcome(p, choice, author, sorted_order):
    """Own visible score and whether this author is first."""
    i, j = choice[author], choice[1 - author]
    first = (p[i], -i) > (p[j], -j) if sorted_order else author == 0
    return p[i], first


def forbidden(p, q, author, before, after, sorted_order):
    old, first = outcome(p, before, author, sorted_order)
    new, now_first = outcome(q, after, author, sorted_order)
    return new < old or (first and not now_first)


def implications(profiles, cap, sorted_order):
    """Each arc p -> q means choosing D at p forces D at q."""
    graph = {p: [] for p in profiles}
    for p in profiles:
        for i in range(4):
            if p[i] == cap:
                continue
            q = p[:i] + (p[i] + 1,) + p[i+1:]
            a = i // 2
            if forbidden(p, q, a, D, O, sorted_order):
                graph[p].append(q)
            if forbidden(p, q, a, O, D, sorted_order):
                graph[q].append(p)  # contrapositive
    return graph


def upper_path(graph, d, o, target):
    """Shortest path of implications showing that strict improvement is impossible."""
    prev = {p: None for p in graph if o[p] <= target}
    queue = deque(prev)
    while queue:
        p = queue.popleft()
        if d[p] <= target:
            path = []
            while p is not None:
                path.append(p)
                p = prev[p]
            return path[::-1]
        for q in graph[p]:
            if q not in prev:
                prev[q] = p
                queue.append(q)
    raise RuntimeError("no upper certificate")


def solve(cap, sorted_order):
    profiles = list(product(range(cap + 1), repeat=4))
    graph = implications(profiles, cap, sorted_order)
    d, o = {}, {}
    for p in profiles:
        d[p], o[p] = ratios(p)
    # First source to visit q has minimum O ratio among all ancestors of q.
    low = {}
    for source in sorted(profiles, key=o.get):
        if source in low:
            continue
        low[source] = o[source]
        stack = [source]
        while stack:
            for q in graph[stack.pop()]:
                if q not in low:
                    low[q] = o[source]
                    stack.append(q)
    target = min(max(low[p], d[p]) for p in profiles)
    policy = {p: D if low[p] < target else O for p in profiles}
    return target, policy, upper_path(graph, d, o, target)



def certificate(cap, sorted_order):
    target, policy, path = solve(cap, sorted_order)
    return {
        "cap": cap,
        "order": "sorted" if sorted_order else "free",
        "target": str(target),
        # itertools.product order with BY changing fastest.
        "choices": "".join("D" if choice == D else "O" for choice in policy.values()),
        "path": path,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cap", nargs="?", type=int, default=4)
    parser.add_argument("--free", action="store_true", help="allow arbitrary display order")
    args = parser.parse_args()
    if args.cap < 1:
        parser.error("use a positive integer cap")
    print(json.dumps(certificate(args.cap, not args.free), indent=2))
