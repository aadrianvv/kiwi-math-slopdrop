#!/usr/bin/env python3
"""Independent replay for Wave 41.4 (verification campaign, 2026-12). Standard library only.

Written independently of stankova-confluence.py: a proper Young diagram is a set of cells
(column, row), rows numbered from the bottom, top-left justified, containing the SW-NE diagonal;
a dot set forms a pattern in Y iff ALL cells where its columns and rows meet lie in Y
(Stankova, Definition 5), not via the bottom-right-corner shortcut.

Usage: python3 independent-grid-check.py N [all]
  For n = 1..N: counts diagrams/transversals, asserts every transversal has a unique terminal
  form under (213)->(123) moves (THEOREM-CRITICAL for N = 6), counts distinct-child forks and the
  maximal join radius. With 'all': classifies all 30 directed length-3 rules on diagrams <= 6.
"""
import sys
from itertools import combinations, permutations
sys.setrecursionlimit(100000)

def diagrams(n):
    # row r (1=bottom..n=top) has length L[r], left-justified, nondecreasing upward,
    # L[r]>=r (proper: contains the SW-NE diagonal), L[n]=n
    def rec(r, prev, acc):
        if r > n:
            if acc[-1] == n:
                yield tuple(acc)
            return
        for L in range(max(prev, r), n + 1):
            yield from rec(r + 1, L, acc + [L])
    for L in rec(1, 1, []):
        yield frozenset((c, r) for r in range(1, n + 1) for c in range(1, L[r - 1] + 1))

def std(v):
    s = sorted(v)
    return tuple(s.index(x) + 1 for x in v)

def moves(p, Y, sigma, tau):
    n = len(p)
    out = []
    for t in combinations(range(n), 3):
        vals = [p[i] for i in t]
        if std(vals) != sigma:
            continue
        # Stankova Def. 5: all rows and columns through the selected dots meet inside Y
        if not all((c + 1, v) in Y for c in t for v in vals):
            continue
        s = sorted(vals)
        q = list(p)
        for i, rk in zip(t, tau):
            q[i] = s[rk - 1]
        out.append(tuple(q))
    return out

def analyse(n, sigma, tau, radius=False):
    bad = None
    nshape = ntr = nfork = 0
    maxrad = 0
    for Y in diagrams(n):
        nshape += 1
        memo = {}
        def term(p):
            if p in memo:
                return memo[p]
            ch = moves(p, Y, sigma, tau)
            r = frozenset().union(*(term(q) for q in ch)) if ch else frozenset([p])
            memo[p] = r
            return r
        def dist(s):
            d = {s: 0}
            L = [s]
            for x in L:
                for y in moves(x, Y, sigma, tau):
                    if y not in d:
                        d[y] = d[x] + 1
                        L.append(y)
            return d
        for p in permutations(range(1, n + 1)):
            if not all((i + 1, p[i]) in Y for i in range(n)):
                continue
            ntr += 1
            T = term(p)
            if len(T) != 1 and bad is None:
                bad = (sorted(Y), p, sorted(T))
            if radius:
                ch = sorted(set(moves(p, Y, sigma, tau)))
                for q, r in combinations(ch, 2):
                    nfork += 1
                    Q, R = dist(q), dist(r)
                    both = Q.keys() & R.keys()
                    assert both
                    maxrad = max(maxrad, min(max(Q[t], R[t]) for t in both))
    return nshape, ntr, nfork, maxrad, bad

if __name__ == "__main__":
    N = int(sys.argv[1])
    for n in range(1, N + 1):
        a = analyse(n, (2, 1, 3), (1, 2, 3), radius=True)
        print("213->123 n=%d shapes=%d transversals=%d forks=%d maxradius=%d nonunique=%s" % (n, *a[:4], a[4]), flush=True)
    if len(sys.argv) > 2:
        res = []
        for s in permutations((1, 2, 3)):
            for t in permutations((1, 2, 3)):
                if s == t:
                    continue
                first = None
                for n in range(1, 7):
                    b = analyse(n, s, t)[4]
                    if b:
                        first = (n, b)
                        break
                res.append((s, t, first))
                tag = 'confluent<=6' if first is None else 'FAILS n=%d Y=%s p=%s terminals=%s' % (first[0], first[1][0], first[1][1], first[1][2])
                print(''.join(map(str, s)), '->', ''.join(map(str, t)), tag, flush=True)
        print("confluent rules:", [''.join(map(str, s)) + '->' + ''.join(map(str, t)) for s, t, f in res if f is None])
