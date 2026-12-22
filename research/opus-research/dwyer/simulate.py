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

print("Part 2: elementary facts of Section 3 on random polygons")
bad = tests = 0
for _ in range(300):
    V = rng.normal(size=(rng.integers(3, 9), 2)) * [1, rng.choice([1, .1])]
    h = ConvexHull(V); N, b = h.equations[:, :2], h.equations[:, 2]
    lo, hi = V.min(0), V.max(0)
    X = lo + (hi - lo) * rng.random((40000, 2)); X = X[(X @ N.T + b <= 0).all(1)]
    D = max(np.linalg.norm(x - y) for x in V for y in V)
    # nearest point: choose p on an edge or vertex and a normal direction u there
    i = rng.integers(len(h.simplices)); e = h.simplices[i]
    if rng.random() < .5:
        lam = rng.random(); p = lam * V[e[0]] + (1 - lam) * V[e[1]]; u = N[i]
    else:
        v = e[0]; p = V[v]; act = N[np.abs(N @ p + b) < 1e-9]
        w = rng.random(len(act)); u = w @ act; u /= np.linalg.norm(u)
    t = D * 10 ** rng.uniform(-2, 3); r = t + D * 10 ** rng.uniform(-1.5, 0)
    H = r * r - t * t; z = p + t * u
    A = np.linalg.norm(X - z, axis=1) <= r; vol = A.sum()
    if vol < 300: continue
    tests += 1
    dep = (p - X) @ u
    A2 = ((X - p) ** 2).sum(1) + 2 * t * dep <= H
    f = r * r - ((X - z) ** 2).sum(1)
    dist = -(X @ N.T + b).max(1)
    ok = (A == A2).mean() > .9999
    ok &= dist[A].max() <= dep[A].max() + 1e-9 <= r - t + 2e-9
    integral = f[A].sum()
    ok &= H * vol / 3 * .97 <= integral <= H * vol * 1.0001
    if H > 2 * D * D:
        k = H / (4 * t); s1, s2 = dep <= k, dep <= 2 * k
        ok &= (A | ~s1).all() and (s2 | ~A).all() and s2.sum() <= 4 * vol * 1.05
    bad += not ok
print(f"{tests} balls tested, {bad} violations")
