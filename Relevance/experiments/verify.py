#!/usr/bin/env python3
"""Check lower and upper certificates without using the synthesis algorithm."""
import json
import sys
from fractions import Fraction
from itertools import product


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def page(p, letter, order):
    tweets = [0, 3] if letter == "D" else [1, 2]
    if order == "sorted":
        tweets.sort(key=lambda i: (-p[i], i))
    return tweets


def quality(p, letter):
    best = max(p[0] + p[3], p[1] + p[2])
    if not best:
        return Fraction(1)
    return Fraction(sum(p[i] for i in page(p, letter, "free")), best)


def shown(p, letter, order):
    # For each author store the selected score and the zero-based rank.
    return {i // 2: (p[i], rank) for rank, i in enumerate(page(p, letter, order))}


def check_policy(cap, order, choices):
    """Enumerate all improvements, including simultaneous raises of both scores."""
    values = range(cap + 1)
    profiles = list(product(values, repeat=4))
    require(len(profiles) == len(choices) and set(choices) <= {"D", "O"}, "invalid policy")
    table = {p: shown(p, c, order) for p, c in zip(profiles, choices)}
    for p, observations in table.items():
        for author, (score, rank) in observations.items():
            i = 2 * author
            for x in range(p[i], cap + 1):
                for y in range(p[i+1], cap + 1):
                    q = p[:i] + (x, y) + p[i+2:]
                    new_score, new_rank = table[q][author]
                    require(new_score >= score and new_rank <= rank, (author, p, q))
    return min(quality(p, c) for p, c in zip(profiles, choices))


def check_certificate(data):
    cap, order = data["cap"], data["order"]
    target = Fraction(data["target"])
    require(type(cap) is int and cap > 0 and order in {"sorted", "free"}, "bad parameters")
    require(check_policy(cap, order, data["choices"]) == target, "lower bound failed")
    path = [tuple(p) for p in data["path"]]
    require(path and all(len(p) == 4 and all(type(i) is int and 0 <= i <= cap for i in p)
                         for p in path), "bad profile")
    # To do strictly better, D must be chosen at the start and O at the end.
    require(quality(path[0], "O") <= target and quality(path[-1], "D") <= target,
            "endpoints do not force opposite choices")
    for p, q in zip(path, path[1:]):
        changed = [i for i in range(4) if p[i] != q[i]]
        require(len(changed) == 1, "expected one changed tweet")
        i = changed[0]
        # Suppose p chose D and q chose O. Check the actual direction of improvement.
        left, right = (p, "D"), (q, "O")
        if p[i] > q[i]:
            left, right = right, left
        old, before = shown(*left, order)[i // 2]
        new, after = shown(*right, order)[i // 2]
        # With unrestricted ordering, only a score drop proves impossibility.
        require(new < old or (order == "sorted" and after > before), (p, q))
    return target


if __name__ == "__main__":
    data = json.load(sys.stdin)
    result = check_certificate(data)
    print(f"Verified optimum {result} for {len(data['choices'])} profiles ({data['order']}).")
