#!/usr/bin/env python3
"""Replay the eight integer transport tables in the companion note."""
from pathlib import Path
import re
from collections import deque

note = Path(__file__).with_name("doubling-convex-censor-obstruction.md")
rows = [line.split("|")[1:5] for line in note.read_text().splitlines()
        if re.match(r"^\|\s\d+→\d+\s\|", line)]
assert len(rows) == 8

def vertex(s):
    return int(re.match(r"\d+", s)[0]), (1 if s.endswith("+") else
                                        -1 if s.endswith("−") else 0)

def replay(row, infinite):
    n = 14 if infinite else 12
    adj = [set() for _ in range(n)]
    for clique in ([0, 1, 3, 4, 5, 6], [0, 2, 7, 8, 9, 10],
                   [1, 2, *range(11, n)]):
        for v in clique:
            adj[v].update(w for w in clique if w != v)
    dist = []
    for v in range(n):
        d = {v: 0}
        q = deque([v])
        while q:
            u = q.popleft()
            for w in adj[u] - d.keys():
                d[w] = d[u] + 1
                q.append(w)
        dist.append(d)
    edge, denominator, moves, expected = [s.strip() for s in row]
    denominator = int(denominator)
    source, target = map(int, edge.split("→"))

    def numerator(v):
        neighbors = [(w, 0) for w in adj[v]]
        if infinite:
            neighbors += [(v, 1), (v, -1)]
        assert denominator % (2 * len(neighbors)) == 0
        return {(v, 0): denominator // 2, **{
            w: denominator // (2 * len(neighbors)) for w in neighbors}}

    a, b = numerator(source), numerator(target)
    for w in a.keys() & b.keys():
        m = min(a[w], b[w])
        a[w] -= m
        b[w] -= m
    cost = 0
    for move in moves.split(";"):
        s, t, multiplicity = re.fullmatch(
            r"(.+?)→([^:]+)(?::(\d+)(?: each)?)?", move.strip()).groups()
        m = int(multiplicity or 1)
        for sign in ("+", "−") if "±" in s+t else ("",):
            x = vertex(s.replace("^±", sign))
            y = vertex(t.replace("^±", sign))
            assert a[x] >= m and b[y] >= m
            a[x] -= m
            b[y] -= m
            cost += m * (dist[x[0]][y[0]] + abs(x[1]-y[1]))
    assert all(v == 0 for v in a.values())
    assert all(v == 0 for v in b.values())
    assert cost == int(expected) <= denominator
    print(("product" if infinite else "finite"), edge, f"{cost}/{denominator}")

for j, row in enumerate(rows):
    replay(row, j >= 4)
