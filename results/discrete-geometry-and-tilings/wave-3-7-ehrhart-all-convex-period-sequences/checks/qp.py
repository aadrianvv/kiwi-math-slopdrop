"""Exact lattice-point counting and quasi-polynomial extraction (independent check, Wave 3.7)."""
from fractions import Fraction as Fr
from math import gcd, floor, ceil
from functools import reduce
import numpy as np


def lcm(*a):
    return reduce(lambda x, y: x * y // gcd(x, y), a, 1)


def int_rows(rows):
    """rows: list of (a(list of Fraction/int), b(Fraction/int)) meaning a.x <= b.
    Return integer rows (alpha, num, den) meaning alpha.x <= k*num/den, scaled so alpha integral and
    k*num/den is compared exactly: we store alpha_scaled.x*den <= k*num."""
    out = []
    for a, b in rows:
        a = [Fr(v) for v in a]
        b = Fr(b)
        m = lcm(*[v.denominator for v in a], b.denominator)
        out.append(([int(v * m) for v in a], int(b * m)))
    return out


def count(rows, box, k):
    """#{x in Z^D : a.x <= k*b for all rows}, box = list of (lo, hi) Fractions for the polytope (k=1);
    the last coordinate is solved for exactly, the others enumerated (vectorised)."""
    R = int_rows(rows)
    D = len(R[0][0])
    rng = [np.arange(floor(k * lo), ceil(k * hi) + 1, dtype=np.int64) for lo, hi in box[:-1]]
    if D == 1:
        grids = []
        npts = 1
    else:
        grids = np.meshgrid(*rng, indexing="ij")
        grids = [g.ravel() for g in grids]
        npts = grids[0].size
    big = np.int64(1) << 60
    lb = np.full(npts, -big, dtype=np.int64)
    ub = np.full(npts, big, dtype=np.int64)
    ok = np.ones(npts, dtype=bool)
    for a, b in R:
        rest = np.zeros(npts, dtype=np.int64)
        for c, g in zip(a[:-1], grids):
            if c:
                rest += c * g
        rhs = k * b - rest
        c = a[-1]
        if c > 0:
            ub = np.minimum(ub, np.floor_divide(rhs, c))
        elif c < 0:
            lb = np.maximum(lb, -np.floor_divide(rhs, -c))
        else:
            ok &= rhs >= 0
    n = np.where(ok, np.maximum(ub - lb + 1, 0), 0)
    assert (ub[ok] < big // 2).all() and (lb[ok] > -big // 2).all(), "unbounded"
    return int(n.sum())


def interp(xs, ys):
    """exact Lagrange interpolation -> coefficient list (low to high)."""
    n = len(xs)
    coef = [Fr(0)] * n
    for i in range(n):
        # basis polynomial
        poly = [Fr(1)]
        den = Fr(1)
        for j in range(n):
            if j == i:
                continue
            poly = [Fr(0)] + poly  # multiply by x
            for t in range(len(poly) - 1):
                poly[t] -= xs[j] * poly[t + 1]
            den *= xs[i] - xs[j]
        for t in range(n):
            coef[t] += ys[i] * poly[t] / den
    return coef


def quasi(f, D, L, extra=1):
    """f: k -> count. Returns c[i][rho] for i=0..D, rho mod L, verified on `extra` additional points."""
    c = [[None] * L for _ in range(D + 1)]
    for rho in range(L):
        ks = [rho + L * j for j in range(D + 1 + extra) if rho + L * j >= 1]
        while len(ks) < D + 1 + extra:
            ks.append(ks[-1] + L)
        ys = [Fr(f(k)) for k in ks]
        co = interp(ks[: D + 1], ys[: D + 1])
        for k, y in zip(ks[D + 1:], ys[D + 1:]):
            assert sum(cc * k**i for i, cc in enumerate(co)) == y, "not a quasi-polynomial of this period"
        for i in range(D + 1):
            c[i][rho] = co[i]
    return c


def least_period(vals):
    L = len(vals)
    for q in range(1, L + 1):
        if L % q == 0 and all(vals[r] == vals[(r + q) % L] for r in range(L)):
            return q


def mobius(n):
    res, m, p = 1, n, 2
    while p * p <= m:
        if m % p == 0:
            m //= p
            if m % p == 0:
                return 0
            res = -res
        p += 1
    if m > 1:
        res = -res
    return res


def pivot(vals, p):
    """vals: function on Z/L with L multiple of p, assumed p-periodic. Averaged p-pivot beta_p."""
    L = len(vals)
    A = {}
    for q in range(1, p + 1):
        if p % q == 0:
            A[q] = sum(vals[(j * (p // q)) % L] for j in range(q)) / Fr(q)
    return sum(mobius(q) * A[q] for q in A)
