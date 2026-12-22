#!/usr/bin/env python3
"""Checks for Section 5 of PROOF.md. (1) exact: the seven-point family is a convex geometry,
z lies in the closure of every 4-subset and of no 3-subset of {1..6}.  (2) floating point:
the set {u: h_z(u) > h_i(u)} has at most four boundary points, random (also degenerate) ellipses."""
from itertools import combinations
import numpy as np
Z = 1 << 6; ALL = 127
F = {s for s in range(128) if s & Z or bin(s).count('1') <= 3}
assert 0 in F and ALL in F and all(a & b in F for a in F for b in F)
assert all(s == ALL or any(not s >> x & 1 and s | 1 << x in F for x in range(7)) for s in F)
def cl(a):
    r = ALL
    for s in F:
        if a & ~s == 0: r &= s
    return r
assert all(cl(sum(1 << i for i in c)) & Z for c in combinations(range(6), 4))
assert not any(cl(sum(1 << i for i in c)) & Z for c in combinations(range(6), 3))
print('seven-point family: convex geometry, closed sets', len(F), '; 4-subsets capture z, 3-subsets do not')
rng = np.random.default_rng(3); th = 2*np.pi*(np.arange(20000)+.37)/20000
U = np.stack([np.cos(th), np.sin(th)]); worst = {}
def h():
    k = rng.integers(3); S = rng.normal(size=(2, 2))
    if k == 1: S = np.outer(rng.normal(size=2), rng.normal(size=2))
    if k == 2: S = 0*S
    return ['ellipse', 'segment', 'point'][k], .4*rng.normal(size=2) @ U + np.linalg.norm(S.T @ U, axis=0)
for _ in range(30000):
    (a, x), (b, y) = h(), h(); s = x > y
    worst[a] = max(worst.get(a, 0), int((s != np.roll(s, 1)).sum()))
print('largest number of boundary points seen, by type of K_z:', dict(sorted(worst.items())))
