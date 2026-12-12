#!/usr/bin/env python3
"""Exact replay of the inertia of U = C + C^T for the 4th Cartesian power of the
point-line incidence poset of PG(2,3) (Wave 37.1).  Written in the 2026-12
verification campaign; the original "included rational replay" was not bundled.

Steps (all exact, integers / sympy):
 1. Build PG(2,3) (13 points, 13 lines), check B B^T = 3I + J.
 2. By the congruence of the proof, U is congruent to a direct sum of 16x16 blocks
    X + X^T, X = D_{s1} (x) ... (x) D_{s4}, s_i in {4, sqrt 3} (s = 4 once and sqrt 3
    twelve times per factor).  Diagonal congruence diag(s,1) turns D_s into the
    integer matrix [[s^2, s^2], [0, 1]].  Inertia of each of the five block types
    (m = number of s = 4 factors) is computed exactly from the characteristic
    polynomial (real-rooted, so Descartes' rule of signs is exact).
 3. Cross-check of the block method on the 2nd Cartesian power (676 x 676) by a
    direct floating-point eigenvalue computation (numpy).
Expected final line: inertia (pos, neg, zero) = (187016, 269960, 0)
"""
import itertools
from math import comb
import numpy as np
import sympy as sp

# 1. PG(2,3)
F = 3
vecs = [v for v in itertools.product(range(F), repeat=3) if any(v)]
def normalize(v):
    for x in v:
        if x:
            inv = pow(x, -1, F)
            return tuple((inv * y) % F for y in v)
pts = sorted({normalize(v) for v in vecs})
assert len(pts) == 13
lines = pts  # dual coordinates
B = sp.Matrix(13, 13, lambda i, j: 1 if sum(a * b for a, b in zip(pts[i], lines[j])) % F == 0 else 0)
assert B * B.T == 3 * sp.eye(13) + sp.ones(13, 13)

def descartes(p):
    c = [x for x in p.all_coeffs() if x != 0]
    return sum(1 for a, b in zip(c, c[1:]) if a * b < 0)

x = sp.symbols('x')
def inertia(U):
    p = sp.Poly(U.charpoly(x).as_expr(), x)
    zero = 0
    while p.eval(0) == 0:
        p = sp.Poly(sp.quo(p.as_expr(), x), x); zero += 1
    pos = descartes(p)
    neg = descartes(sp.Poly(p.as_expr().subs(x, -x), x))
    assert pos + neg + zero == U.shape[0]
    return pos, neg, zero

def Dint(s2):
    return sp.Matrix([[s2, s2], [0, 1]])
def kron(A, Bm):
    return sp.Matrix(sp.kronecker_product(A, Bm))

# 2. five block types for the 4th power
tot = [0, 0, 0]
for m in range(5):
    X = sp.Matrix([[1]])
    for s2 in [16] * m + [3] * (4 - m):
        X = kron(X, Dint(s2))
    inn = inertia(X + X.T)
    mult = comb(4, m) * 12 ** (4 - m)
    print(f"m={m} bad factors: block inertia {inn}, multiplicity {mult}")
    for t in range(3):
        tot[t] += mult * inn[t]
assert sum(tot) == 26 ** 4

# 3. cross-check of the block method on the 2nd power
Z = np.block([[np.eye(13), np.array(B.tolist(), dtype=float)], [np.zeros((13, 13)), np.eye(13)]])
Z2 = np.kron(Z, Z)
ev = np.linalg.eigvalsh(Z2 + Z2.T)
direct = (int((ev > 1e-8).sum()), int((ev < -1e-8).sum()), int((abs(ev) <= 1e-8).sum()))
pred = [0, 0, 0]
for m in range(3):
    X = sp.Matrix([[1]])
    for s2 in [16] * m + [3] * (2 - m):
        X = kron(X, Dint(s2))
    inn = inertia(X + X.T)
    for t in range(3):
        pred[t] += comb(2, m) * 12 ** (2 - m) * inn[t]
print(f"2nd power: direct {direct}, block method {tuple(pred)}")
assert direct == tuple(pred)
print(f"inertia (pos, neg, zero) = {tuple(tot)}")
assert tuple(tot) == (187016, 269960, 0)
