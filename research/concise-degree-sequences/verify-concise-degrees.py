#!/usr/bin/env python3
"""Check split-graph and binary-table realizations without interval recurrences."""
from functools import lru_cache
from itertools import combinations, product


def margins(w):
    rows = []
    n = 1
    for ch in 'L'+w+'L':
        if ch == 'L':
            rows.append(n)
        else:
            assert ch == 'U'
            n += 1
    cols = [sum(a >= j for a in rows) for j in range(1, n+2)]
    cols[0] -= 1
    cols[-1] += 1
    return tuple(rows), tuple(cols)


def combine(w):
    A, B = (), ()
    for subword in w.split("J"):
        X, Y = margins(subword)
        B = B + tuple(y+len(A) for y in Y)
        A = tuple(a+len(Y) for a in A) + X
    return A, B


def target(w):
    a = b = 1
    for ch in w:
        a, b = {"L": (a+b, b), "U": (a, a+b), "J": (a+b, a+b)}[ch]
    return a+b


@lru_cache(None)
def tables(A, B):
    if not A:
        return int(not any(B))
    if any(y < 0 or y > len(A) for y in B):
        return 0
    return sum(tables(A[1:], tuple(sorted(y-(i in S) for i, y in enumerate(B))))
               for S in combinations(range(len(B)), A[0]))


@lru_cache(None)
def graphs(D):
    if not D:
        return 1
    if D[0] < 0 or D[-1] >= len(D):
        return 0
    # Labelled neighbors are chosen separately even for equal degrees.
    return sum(graphs(tuple(sorted(d-(i in S) for i, d in enumerate(D[:-1]))))
               for S in combinations(range(len(D)-1), D[-1]))


if __name__ == "__main__":
    total = 0
    for m in range(8):
        for letters in product("LUJ", repeat=m):
            w = "".join(letters)
            if m+4+3*w.count('J') > 11:
                continue
            A, B = combine(w)
            D = tuple(sorted(tuple(len(A)-1+a for a in A)+B))
            assert len(D) == m+4+3*w.count('J')
            assert graphs(D) == tables(tuple(sorted(A, reverse=True)), B) == target(w), w
            total += 1
    print(total, "words checked by independent labeled enumeration.")

