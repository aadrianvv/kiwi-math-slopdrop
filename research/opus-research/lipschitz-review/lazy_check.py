#!/usr/bin/env python3
"""Independent referee test of Proposition 1 for m=2, d=3 (true constants, N = 3(24jRn)^d).
Points are stored as (leaf cell -> multiplicity); y_i is evaluated lazily along the chain that f selects.
Capacities, l_k and the root bound are exact (integers/Fractions); positions and f are floating point."""
from fractions import Fraction as F
from math import ceil
import numpy as np
rng = np.random.default_rng(7)
m, d = 2, 3; R, q = 2**(2*d), 2**(2*d-1)

def setup(j, n, kind):
    r0 = 4*n; K = 0
    while F(r0, R**K) > F(1, 2*j): K += 1
    l = [F(2*j*R*r0)]
    for k in range(K): l.append(l[-1]/q + j*F(r0, R**k))
    N = 3*(24*j*R*n)**d; side = R**K
    if kind == "annulus":          # thin annulus next to |x|=n, one leaf wide
        lo, hi = side//4, 3*side//4-1
        t = np.arange(lo, hi+1); a = np.full_like(t, lo); b = np.full_like(t, hi)
        cells = np.unique(np.concatenate([np.c_[t, a], np.c_[t, b], np.c_[a, t], np.c_[b, t]]), axis=0)
        w = np.ones(len(cells))
    elif kind == "one leaf": cells = np.array([[3*side//4-1, side//3]]); w = np.ones(1)
    elif kind == "4 leaves at a corner":   # cluster straddling a cube boundary of level 1
        s = side//2; cells = np.array([[s-1, s-1], [s-1, s], [s, s-1], [s, s]]); w = np.ones(4)
    elif kind == "skewed":         # random cells, multiplicities over many scales
        cells = np.unique(rng.integers(side//4, 3*side//4, (40000, 2)), axis=0); w = rng.pareto(.5, len(cells))+1e-9
    cnt = [int(v) for v in np.floor(w/w.sum()*N*(1-1e-9))]; cnt[0] += N-sum(cnt)
    assert min(cnt) >= 0 and sum(cnt) == N
    c = ceil(l[K]); caps = [None]*(K+1)
    caps[K] = {tuple(map(int, u)): v//c**d for u, v in zip(cells, cnt)}
    for k in range(K-1, -1, -1):
        s = {}
        for (a, b), v in caps[k+1].items(): s[a//R, b//R] = s.get((a//R, b//R), 0)+v
        caps[k] = {P: v//q**d for P, v in s.items()}
    kids = [{} for _ in range(K)]
    for k in range(K):
        for (a, b), v in caps[k+1].items():
            if v: kids[k].setdefault((a//R, b//R), []).append(((a, b), v))
    return r0, K, l, c, caps, kids

def controlled(f, j, n, S):
    """follow f down the tree; return |f(x_i)-y_i| for the index i the proof produces"""
    r0, K, l, c, caps, kids = S
    ctr = lambda k, P: np.array([(P[t]+.5)*r0/R**k-2*n for t in range(m)])
    P = (0, 0); Z = np.zeros(d); rank = 0        # Z = centre of the value cube, rank = its number within P's family
    for k in range(K):
        s = float(l[k]); v = f(ctr(k, P)); u = (v-Z)/s+.5
        assert (u > -1e-9).all() and (u < 1+1e-9).all()
        g = np.clip(np.floor(u*q), 0, q-1).astype(int)
        no = rank*q**d+int(g[0])*q*q+int(g[1])*q+int(g[2])
        for Pc, cap in kids[k][P]:
            if no < cap: break
            no -= cap
        else: raise AssertionError("capacity exceeded")
        Z = Z+(g-(q-1)/2)*s/q; rank = no; P = Pc
    v = f(ctr(K, P)); g = np.clip(np.floor(v-Z+c/2), 0, c-1); y = Z+g-(c-1)/2
    assert rank < caps[K][P]
    x = ctr(K, P)+rng.choice([-.5, .5], m)*r0/R**K          # worst position in the closed leaf
    return np.abs(f(x)-y).max()

def randf(j, n):
    A = int(rng.integers(1, 40)); p = rng.uniform(-2*n, 2*n, (d, A, m)); a = rng.uniform(0, 2*j*n, (d, A)); sg = rng.choice([-1, 1], d)
    if rng.random() < .3: a *= .01
    g = lambda x: sg*(a+j*np.abs(p-x).max(2)).min(1)
    s = -g(np.zeros(m))+rng.uniform(-j, j, d)
    return lambda x: g(x)+s
for j, n in ((1, 1), (2, 3), (1, 40), (3, 100)):
    for kind in ("annulus", "one leaf", "4 leaves at a corner", "skewed"):
        S = setup(j, n, kind); assert S[4][0][0, 0] >= 1
        w = max(controlled(randf(j, n), j, n, S) for _ in range(1500)); assert w <= .75+1e-6
        print(f"j={j} n={n} K={S[1]} l_K={float(S[2][-1]):.2f} {kind:21s} root capacity={S[4][0][0,0]}  max |f(x_i)-y_i|={w:.3f}")
# parameters of Proposition B, exact
for d_ in range(1, 6):
    for j in (1, 2, 5):
        for n in (1, 2, 9, 1000, 10**9):
            r0 = 4*n; K = 0
            while F(r0, 2**K) > F(1, 2*j): K += 1
            l = F(4*j*r0)
            for k in range(K): l = l/2+j*F(r0, 2**k)
            assert l*2**K == 2*j*r0*(K+2) and l >= 1 and K >= 1
            N = (K+2)*(16*j*n*(K+2))**d_
            assert F(N, (2**K*ceil(l))**d_)-(K+1) >= 1
print("all assertions passed")
