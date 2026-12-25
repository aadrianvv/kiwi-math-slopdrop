#!/usr/bin/env python3
"""Checks for STATUS.md (Lipschitz-controlling sequences, m < d).  Needs numpy.
Part 1 (exact integers/rationals): the parameter inequalities used in the proof.
Part 2 (exact rationals): recursion for l_k and the final count, many (m,d,j,n).
Part 3 (floating point sanity test, not part of the proof): builds the values y_i literally as in
the proof for uneven point sets with m=1,d=2, and tests them on random and on greedy Lipschitz functions."""
from fractions import Fraction as F
from itertools import product
import numpy as np

for d in range(2, 9):
    for m in range(1, d):
        R, q = 2**(2*d), 2**(2*d-1)
        assert R == 2*q and F(R**m, q**d) <= F(1, 2**d) <= F(1, 4)
print("part 1 ok")

def params(m, d, j, n):
    R, q = 2**(2*d), 2**(2*d-1); r0 = 4*n
    ks = 0
    while F(r0, R**ks) > F(1, 2*j): ks += 1
    l = [F(2*j*R*r0)]
    for k in range(ks): l.append(l[-1]/q + j*F(r0, R**k))
    return R, q, r0, ks, l
for m, d, j, n in product(range(1, 5), range(2, 6), (1, 2, 5), (1, 2, 7, 100, 10**6)):
    if m >= d: continue
    R, q, r0, ks, l = params(m, d, j, n)
    assert ks >= 1 and l[ks] >= 1 and q**ks*l[ks] <= 3*j*R*r0 and l[0]/2 >= j
    c = -((-l[ks].numerator)//l[ks].denominator)            # ceiling
    N = 3*(24*j*R*n)**d
    low = F(N, (q**ks*c)**d) - sum(F(R**m, q**d)**k for k in range(ks+1))
    assert low > 1
print("part 2 ok")

def build(x, j, n):
    """m=1, d=2.  Returns y (nan if unused) or None if the capacity of the root is 0."""
    R, q, r0, ks, l = params(1, 2, j, n); l = [float(t) for t in l]
    c = int(np.ceil(l[ks]-1e-12)); idx = np.floor((x+2*n)/(r0/R**ks)).astype(int)
    order = np.argsort(idx, kind="stable"); cnt = np.bincount(idx, minlength=R**ks)
    start = np.concatenate([[0], np.cumsum(cnt)])
    caps = [cnt//c**2]
    for k in range(ks): caps.append(caps[-1].reshape(-1, R).sum(1)//q**2)
    caps = caps[::-1]
    if caps[0][0] < 1: return None
    y = np.full((len(x), 2), np.nan)
    cur = {0: np.zeros((1, 2))}                              # centres of value cubes at each x-cube
    for k in range(ks):
        g = (np.arange(q)-(q-1)/2)*l[k]/q
        off = np.array([(a, b) for a in g for b in g]); nxt = {}
        for P, Z in cur.items():
            small = (Z[:, None, :]+off[None]).reshape(-1, 2); s = 0
            for Pc in range(P*R, P*R+R):
                t = small[s:s+caps[k+1][Pc]]; s += len(t)
                if len(t): nxt[Pc] = t
            assert s == len(small)
        cur = nxt
    g = (np.arange(c)-(c-1)/2); off = np.array([(a, b) for a in g for b in g])
    for P, Z in cur.items():
        v = (Z[:, None, :]+off[None]).reshape(-1, 2)
        y[order[start[P]:start[P]+len(v)]] = v
    return y

rng = np.random.default_rng(1)
def cantor(N, n):
    return n*(2*sum(2*rng.integers(0, 2, N)*3.0**-(i+1) for i in range(20))-1)
for n in (1, 3):
    j = 1
    for name in ("uniform", "cantor", "clusters"):
        N = 200000
        while True:
            x = {"uniform": lambda: rng.uniform(-n, n, N), "cantor": lambda: cantor(N, n),
                 "clusters": lambda: np.clip(rng.choice([-.9*n, .1*n, .7*n], N, p=[.6, .3, .1])+rng.normal(0, .01, N), -n, n)}[name]()
            y = build(x, j, n)
            if y is not None: break
            N = int(1.3*N)
        used = ~np.isnan(y[:, 0]); xs, ys = x[used], y[used]; o = np.argsort(xs); xs, ys = xs[o], ys[o]
        t = np.linspace(-n, n, 60*n+1); h = t[1]-t[0]; worst = 0
        for trial in range(300):
            kind = trial % 3
            if kind == 0: s = rng.uniform(-1, 1, (len(t)-1, 2))
            elif kind == 1: s = np.repeat(rng.choice([-1, 1], (len(t)//10+1, 2)), 10, 0)[:len(t)-1]
            else:                                            # greedy: at each step the slope staying farthest from the values
                s = None
            f = np.zeros((len(t), 2)); f[0] = rng.uniform(-.5, .5, 2)
            if s is not None: f[1:] = f[0]+np.cumsum(j*s*h, 0)
            else:
                for i in range(len(t)-1):
                    a, b = np.searchsorted(xs, [t[i], t[i+1]]); best = (-1, None)
                    for sl in product((-1, 0, 1), repeat=2):
                        e = f[i]+j*h*np.array(sl)
                        dist = np.abs(ys[a:b]-e).max(1).min() if b > a else 9
                        dist += 1e-6*rng.random()
                        if dist > best[0]: best = (dist, e)
                    f[i+1] = best[1]
            i0 = np.argmin(np.abs(t)); shift = f[i0]
            if np.abs(shift).max() > j: f = f-shift+rng.uniform(-j, j, 2)
            fx = np.stack([np.interp(xs, t, f[:, 0]), np.interp(xs, t, f[:, 1])], 1)
            m_ = np.abs(fx-ys).max(1).min(); worst = max(worst, m_); assert m_ < 1, (n, name, trial, m_)
        print(f"part 3: n={n} {name:8s} points={N} used={used.sum()}  max over 300 functions of min_i|f(x_i)-y_i| = {worst:.3f} (<1)")
# Part 4 (floating point): Lemma 2 (order-preserving fixed point) with m=1, d=2, lexicographic h
for trial in range(400):
    S, j, n = 7, 1, 1; x = np.sort(rng.uniform(-n, n, S*S)**3).reshape(S, S)
    tau = np.zeros((S, S))
    for a in range(S):
        for b in range(S):
            c = [0.0]
            if a: c.append(tau[a-1, b]+j*abs(x[a, b]-x[a-1, b]))
            if b: c.append(tau[a, b-1]+j*abs(x[a, b]-x[a, b-1]))
            tau[a, b] = max(c)
    assert S >= 2*(j*n+j)+1+tau.max()-1e-9
    t = np.linspace(-n, n, 41); f = np.cumsum(rng.choice([-1, 1], (41, 2))*(t[1]-t[0]), 0); f = f-f[20]+rng.uniform(-j, j, 2)
    fx = np.stack([np.interp(x, t, f[:, i]) for i in (0, 1)], -1)
    zz = np.stack(np.meshgrid(np.arange(1, S+1), np.arange(1, S+1), indexing="ij"), -1)
    y = zz-tau[..., None]-(j*n+j)-0.5
    assert np.abs(fx-y).max(-1).min() <= 0.5+1e-9
print("part 4 ok")
print("all assertions passed")
