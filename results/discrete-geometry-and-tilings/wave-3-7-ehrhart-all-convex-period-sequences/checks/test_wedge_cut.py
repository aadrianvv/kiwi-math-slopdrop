"""SANITY-ONLY (Wave 3.7, Sections 3 and 5): (B) the wedge over a cap has no nonconstant coefficient above degree i,
and its degree-i periodic part is prod C_j times the degree-0 periodic part of the cap; (C) the corner-cut count
binom(ceil(Mk/p)+d-1, d), its degree-(d-1) periodic part, and the pivot of g."""
from fractions import Fraction as Fr
from math import comb, ceil
from qp import count, quasi, least_period, pivot
from test_caps import cap_rows

# ---- Test B: wedge over a D-dim cap, i extra coordinates (Section 3) ----
def wedge_rows(D, U, p, sign, Hs, bs):
    rows, box, h = cap_rows(D, U, p, sign)
    i = len(Hs)
    d = D + i
    W = []
    for a, b in rows:
        W.append((a + [0] * i, b))
    for j in range(i):
        # 0 <= t_j <= H_j + b_j * nbase(x), nbase = -y (positive in the cap's strict direction)
        a = [0] * d; a[D + j] = -1; W.append((a, 0))
        a = [0] * d; a[D + j] = 1; a[D - 1] = bs[j]; W.append((a, Hs[j]))
    Wbox = box + [(0, H) for H in Hs]
    Cs = [H - b * h for H, b in zip(Hs, bs)]
    return W, Wbox, Cs

def mod_const(v):
    return [x - v[0] for x in v]

print("Test B (wedge degree claim)")
for (D, i, p, U, sign) in [(2, 1, 2, 3, 1), (2, 1, 3, 2, -1), (2, 1, 4, 2, 1), (3, 1, 2, 2, 1), (2, 2, 2, 3, -1), (2, 1, 6, 1, -1)]:
    rows, box, h = cap_rows(D, U, p, sign)
    cQ = quasi(lambda k: count(rows, box, k), D, p)
    Hs = [3 * p * U + 2 + j for j in range(i)]
    bs = [p * (j + 1) for j in range(i)]
    W, Wbox, Cs = wedge_rows(D, U, p, sign, Hs, bs)
    assert all(C > 0 for C in Cs)
    d = D + i
    cW = quasi(lambda k: count(W, Wbox, k), d, p)
    per = [least_period(cW[a]) for a in range(d + 1)]
    prodC = 1
    for C in Cs:
        prodC *= C
    top_ok = all(per[a] == 1 for a in range(i + 1, d + 1))
    lead_ok = mod_const(cW[i]) == [prodC * x for x in mod_const(cQ[0])]
    print(f"  D={D} i={i} p={p} U={U} sign={sign:+d}: periods by degree {per}; above-i constant: {top_ok}; "
          f"deg-i periodic part = prod C_j * (deg-0 part of cap): {lead_ok}")
    assert top_ok and lead_ok

# ---- Test C: smooth-corner cut x_1+...+x_d < M/p (Section 5) ----
print("Test C (corner-cut count and penultimate coefficient)")
for d in (2, 3, 4):
    for p in (2, 3, 4, 6):
        if d == 4 and p == 6:
            continue
        for M in (1, p - 1, p + 1):
            # removed region: x >= 0, sum x < M k / p  <=>  p*sum x <= M k - 1 ... not homogeneous in k,
            # so count directly by enumeration of the simplex sum x <= floor((M k - 1)/p)
            def removed(k):
                m = -(-M * k // p) - 1          # largest integer s with s < Mk/p
                return comb(m + d, d) if m >= 0 else 0
            # brute force check for small k
            def brute(k):
                rows = [([-1 if j == i else 0 for j in range(d)], 0) for i in range(d)]
                rows.append(([1] * d, Fr(M, p)))
                box = [(0, Fr(M, p))] * d
                # strict inequality: count closed simplex minus the lattice points on sum = Mk/p
                closed = count(rows, box, k)
                on = comb(M * k // p + d - 1, d - 1) if (M * k) % p == 0 else 0
                return closed - on
            for k in range(1, 3 * p + 2):
                assert removed(k) == brute(k), (d, p, M, k)
            assert removed(1) == comb(ceil(Fr(M, p)) + d - 1, d)
            c = quasi(removed, d, p)
            g = [Fr(0) if (M * r) % p == 0 else 1 - Fr((M * r) % p, p) for r in range(p)]
            pred = [Fr(M) ** (d - 1) / Fr(p) ** (d - 1) * x for x in g]
            fact = 1
            for t in range(1, d):
                fact *= t
            ok = mod_const(c[d - 1]) == mod_const([x / fact for x in pred]) and least_period(c[d]) == 1
            assert ok, (d, p, M)
        # averaged pivot of g is -(1/2) prod (1 - 1/s)
        g = [Fr(0) if r == 0 else 1 - Fr(r, p) for r in range(p)]
        print(f"  d={d} p={p}: count formula and degree-(d-1) periodic part confirmed; pivot(g) = {pivot(g, p)}")
