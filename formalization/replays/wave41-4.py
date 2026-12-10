#!/usr/bin/env python3
"""Exhaustive external premise for KiwiLean.Wave41_4.SmallCertificate.

Columns, rows and floors are zero-based. Unlike the earlier standalone
checker, enumerate *all* monotone floors, without pruning floor[i] > i.
"""
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations

def check(n):
    rows = range(n)
    triples = tuple(combinations(rows, 3))
    states = tuple(permutations(rows))
    boards = transversals = forks = 0
    for floor in combinations_with_replacement(rows, n):
        boards += 1

        @cache
        def children(p):
            moves = set()
            for i, j, k in triples:
                if floor[k] <= p[j] < p[i] < p[k]:
                    q = p[:i] + (p[j],) + p[i+1:j] + (p[i],) + p[j+1:]
                    if not q < p:
                        raise AssertionError(("not decreasing", floor, p, q))
                    moves.add(q)
            return frozenset(moves)

        @cache
        def terminal(p):
            moves = children(p)
            if not moves:
                return p
            targets = {terminal(q) for q in moves}
            if len(targets) != 1:
                raise AssertionError(("unjoined fork", floor, p, targets))
            return targets.pop()

        for p in states:
            if all(low <= val for low, val in zip(floor, p)):
                transversals += 1
                m = len(children(p))
                forks += m * (m-1) // 2
                terminal(p)
        children.cache_clear()
        terminal.cache_clear()
    return boards, transversals, forks

for n in range(7):
    print(n, *check(n))
