#!/usr/bin/env python3
"""Floating-point sanity check only; NOT part of the proof.

Part 1 samples n uniform points in a square, triangle, cube, tetrahedron and
counts Delaunay d-simplices, k-faces, and simplices with circumcentre outside K.
Part 2 tests, on random exterior balls and random polygons, the elementary facts
of Section 3 of PROOF.md (the identity for A, the layer bound, the two volume
sandwiches), by Monte Carlo volumes.
Run:  python simulate.py
"""
import itertools, math
import numpy as np
from scipy.spatial import Delaunay, ConvexHull

rng = np.random.default_rng(20261222)

def cube(n, d): return rng.random((n, d))
def simplex(n, d):
    e = rng.exponential(size=(n, d + 1)); return (e / e.sum(1, keepdims=True))[:, :d]
def in_cube(z): return ((z >= 0) & (z <= 1)).all(1)
def in_simplex(z): return (z >= 0).all(1) & (z.sum(1) <= 1)

def centres(P, T):
    a = P[T[:, 0]]; M = P[T[:, 1:]] - a[:, None, :]
    return a + np.linalg.solve(2 * M, (M ** 2).sum(2)[..., None])[..., 0]

def faces(T, k):
    return len(np.unique(np.concatenate([np.sort(T[:, c], 1) for c in
               map(list, itertools.combinations(range(T.shape[1]), k + 1))]), axis=0))

C = {2: [1, 3, 2]}
c33 = 24 * math.pi ** 2 / 35
C[3] = [1, 1 + c33, 2 * c33, c33]
print("Part 1: mean of f_k/n; limits:", {d: [round(x, 4) for x in v] for d, v in C.items()})
print("last column: (# simplices with centre outside K) / n^(1-1/d)")
for name, d, gen, ins in (("square", 2, cube, in_cube), ("triangle", 2, simplex, in_simplex),
                          ("cube", 3, cube, in_cube), ("tetrahedron", 3, simplex, in_simplex)):
    for n in (1000, 8000, 64000):
        reps = {1000: 40, 8000: 10, 64000: 2}[n]
        f = np.zeros(d + 1); out = 0
        for _ in range(reps):
            P = gen(n, d); T = Delaunay(P).simplices
            f += [faces(T, k) / n for k in range(d + 1)]
            out += (~ins(centres(P, T))).sum() / n ** (1 - 1 / d)
        print(f"{name:12s} n={n:6d}  f_k/n = {np.round(f / reps, 3)}   {out / reps:.3f}")

print("Part 2: elementary facts of Section 3 on random polygons (d = 2)")
# A is star-shaped about p, so all volumes are integrals over rays from p, on which
# the exit time from K and the roots of phi are explicit.  No Monte Carlo is used.
bad = tests = 0; minratio = 9.; TOL = 1e-3
th = (np.arange(40000) + .5) * 2 * math.pi / 40000; dth = 2 * math.pi / 40000
E = np.stack([np.cos(th), np.sin(th)], 1)
for _ in range(1000):
    P = rng.normal(size=(rng.integers(3, 9), 2)) * [1, rng.choice([1, .1])]
    h = ConvexHull(P); N, b = h.equations[:, :2], h.equations[:, 2]
    D = max(np.linalg.norm(x - y) for x in P for y in P)
    i = rng.integers(len(h.simplices)); e = h.simplices[i]
    if rng.random() < .5:                         # p on an edge, u its normal
        lam = rng.random(); p = lam * P[e[0]] + (1 - lam) * P[e[1]]; u = N[i]
    else:                                         # p a vertex, u in the normal cone
        p = P[e[0]]; act = N[np.abs(N @ p + b) < 1e-9]
        u = rng.random(len(act)) @ act; u /= np.linalg.norm(u)
    t = D * 10 ** rng.uniform(-2, 3); hh = D * 10 ** rng.uniform(-2, 0); r = t + hh
    H = hh * (2 * t + hh)
    slack = -(N @ p + b); slack[np.abs(slack) < 1e-9] = 0
    sp = E @ N.T
    with np.errstate(divide="ignore", invalid="ignore"):
        exitK = np.where(sp > 1e-12, slack / np.where(sp > 1e-12, sp, 1), np.inf).min(1)
    dl = -(E @ u); good = (exitK > 0) & (dl > -1e-9)
    R, dl = exitK[good], np.maximum(dl[good], 0)  # ray length in K, depth per unit length
    q = t * dl; root = H / (q + np.sqrt(q * q + H))   # s^2 + 2 q s = H
    S = np.minimum(R, root); V = (S ** 2).sum() * dth / 2
    integral = (H * S ** 2 / 2 - S ** 4 / 4 - 2 * q * S ** 3 / 3).sum() * dth
    # direct check of (3.1) at the end points of the rays
    y = p + S[:, None] * E[good]
    ok = (np.linalg.norm(y - p - t * u, axis=1) <= r * (1 + 1e-9)).all()
    dist = -(y @ N.T + b).max(1)
    ok &= (dist <= S * dl + 1e-9).all() and (S * dl).max() <= hh * (1 + 1e-6)
    ratio = integral / (H * V / 3); minratio = min(minratio, ratio)
    ok &= ratio >= 1 - TOL and integral <= H * V and V <= math.pi * H * (1 + TOL)
    if H > 2 * D * D:
        k = H / (4 * t)
        with np.errstate(divide="ignore"):
            S1, S2 = np.minimum(R, k / dl), np.minimum(R, 2 * k / dl)
        ok &= (S1 <= S * (1 + 1e-9)).all() and (S <= S2 * (1 + 1e-9)).all()
        ok &= (S2 ** 2).sum() * dth / 2 <= 4 * V * (1 + TOL)
    tests += 1; bad += not ok
print(f"{tests} balls tested, {bad} violations; smallest (integral of phi)/(HV/3) = {minratio:.6f}")
