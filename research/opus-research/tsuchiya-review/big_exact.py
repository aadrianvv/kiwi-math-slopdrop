"""Exact check of (T) and of M >= P at selected large (d,r), including extremes of r/d (integers only; coefficient [z^r] of prod(x-odd or even) by differentiation).
  python big_exact.py"""
from fractions import Fraction
from flint import fmpz_poly
def tree(v):
    if len(v) == 1: return fmpz_poly([-v[0], 1])
    m = len(v)//2; return tree(v[:m])*tree(v[m:])
for d in (150, 199, 201, 400, 999, 1000, 1001, 1500):
    A = tree([2*j - (d - 1) for j in range(d)]).coeffs()          # x = 2s
    rs = sorted({r for f in (0, .002, .01, .05, .1, .3, .5, .6, .8, .9, .97, 1) for e in range(4)
                 for r in [min(max(1, int(f*d)) + e, d - 3), max(d - 3 - 2*e, 1)] if (d - r) % 2 and d - r >= 5})
    worst = None
    for r in rs:
        # binomials C(j,r) times A_j  -> A^(r)/r!
        b = 1; co = []
        for j in range(r, d + 1):
            co.append(int(A[j])*b); b = b*(j + 1)//(j + 1 - r)
        F = fmpz_poly(co)
        C = [int(F(2*i - (d - 1))) for i in range(d//2, d)]
        neg = [i for i, c in enumerate(C) if c < 0]; t = neg[-1] + 1
        assert 1 <= t <= len(C) - 1 and all(C[i] >= C[i-1] for i in range(t, len(C)))
        N = min(C[:-1]); P = max(max(C[:t]), 0)
        assert N == min(C[:t]) == min(-abs(c) for c in C[:t]), (d, r)
        if P:
            q = float(Fraction(-N, P)); worst = min(worst or (q, r), (q, r))
    print(d, "tested r:", len(rs), "from", rs[0], "to", rs[-1], " min M/P %.4f at r=%d" % worst, flush=True)
