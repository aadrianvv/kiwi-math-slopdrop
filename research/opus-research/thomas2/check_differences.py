#!/usr/bin/env python3
"""Exact check of the combinatorial identities (F2)-(F6) used in the proof of
Proposition 3 of PROOF.md, on random finite forests (principal down-sets finite).
A 'point' of X is a path (tuple of labels) in a depth-3 forest; y<=x means y is a
prefix of x.  Fresh labels play the role of infinite orbits.  Moves are finite partial maps
extended by the identity.  Tuples t are pairs of points, coefficients random integers.
Expected last line: ALL CHECKS PASSED"""
import random, itertools, sys
from collections import defaultdict
fresh = itertools.count(1000)
le = lambda y, x: x[:len(y)] == y                       # y <= x
def down(S): return {x[:i] for x in S for i in range(1, len(x)+1)}
class Move:
    """replace prefix b by b2 (same parent), fixing everything not >= b (or b2: swap, so it is a bijection)."""
    def __init__(s, b, b2): s.b, s.b2 = b, b2
    def __call__(s, x):
        if le(s.b, x):  return s.b2 + x[len(s.b):]
        if le(s.b2, x): return s.b + x[len(s.b2):]
        return x
def act(f, u):
    r = defaultdict(int)
    for t, c in u.items(): r[tuple(f(x) for x in t)] += c
    return r
def sub(u, v):
    r = defaultdict(int, u)
    for t, c in v.items(): r[t] -= c
    return {t: c for t, c in r.items() if c}
def comp(fs):                                            # fs applied left to right
    def f(x):
        for g in fs: x = g(x)
        return x
    return f
def run(rng):
    A = set()
    while len(A) < rng.randint(3, 9):
        A |= down([tuple(rng.randint(0, 2) for _ in range(rng.randint(1, 3)))])
    A = down(A); L = sorted(A)
    u = defaultdict(int)
    for _ in range(rng.randint(1, 8)): u[(rng.choice(L), rng.choice(L))] += rng.choice([-2, -1, 1, 2, 3])
    u = {t: c for t, c in u.items() if c}
    e = rng.randint(0, min(3, len(L))); b = rng.sample(L, e)
    def chain(A, b):
        cur, gs = set(A), []
        for x in b:
            g = Move(x, x[:-1] + (next(fresh),)); assert g(x) not in cur
            for y in cur:
                if not le(x, y): assert g(y) == y
            gs.append(g); cur |= {g(y) for y in cur}
        return gs, cur
    gs, Ae = chain(A, b)
    def diff(u, idx):
        for i in idx: u = sub(u, act(gs[i], u))
        return u
    subsets = [S for r in range(e+1) for S in itertools.combinations(range(e), r)]
    assert Ae == {comp([gs[i] for i in S])(y) for S in subsets for y in A}
    for S in subsets:                                    # F2
        gS = comp([gs[i] for i in S])
        for y in A:
            if any(le(b[s], y) for s in S): assert gS(y) not in A
            else: assert gS(y) == y
    for t in u:                                          # F3
        if not set(b) <= down(t): assert diff({t: 1}, range(e)) == {}
    x = diff(u, range(e))
    for c in A - set(b):                                 # F4
        g = Move(c, c[:-1] + (next(fresh),))
        J = [i for i in range(e) if not le(b[i], c)]
        y1 = diff(u, J)
        assert sub(x, act(g, x)) == sub(y1, act(g, y1))
    for j in range(e):                                   # F5
        if any(b[l] != b[j] and le(b[j], b[l]) for l in range(j+1, e)):
            assert x == diff(u, [i for i in range(e) if i != j])
    ok = all(not le(b[j], b[l]) for j in range(e) for l in range(j+1, e))
    if ok:                                               # F6: flips give -difference, same A_e
        for j in range(e):
            gj = gs[j]                                   # an involution here, so gj^{-1}=gj
            G = [comp([gj, gs[i], gj]) for i in range(j)] + [gj] + gs[j+1:]
            v, cur = act(gj, u), {gj(y) for y in A}
            bb = [gj(y) for y in b]
            for i in range(e):
                assert G[i](bb[i]) not in cur
                for y in cur:
                    if not le(bb[i], y): assert G[i](y) == y
                assert set(bb) <= {gj(y) for y in A}
                v = sub(v, act(G[i], v)); cur |= {G[i](y) for y in cur}
            assert cur == Ae
            assert {t: -c for t, c in v.items()} == x
    return ok and e > 1
rng = random.Random(1); n = sum(run(rng) for _ in range(20000))
print("runs 20000, with e>=2 and flips tested:", n); print("ALL CHECKS PASSED")
