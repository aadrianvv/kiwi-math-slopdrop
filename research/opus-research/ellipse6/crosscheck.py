#!/usr/bin/env python3
"""Independent cross-check of the certificate (needs numpy).

usage: xz -dc certificate.txt.xz | python3 crosscheck.py [step]

It shares no code and no numerical method with verify.cpp.
 * It does not enumerate geometries.  From each line of 25 integers it computes the geometry that the six
   functions actually define: closed sets are the intersections of the lower sets occurring in some direction.
 * Those lower sets are read off between consecutive critical angles.  The critical angles are the zeros of
   f_i-f_j, found as unit-circle eigenvalues of a companion matrix.  This is floating point: it is a check on
   the exact verifier, not part of the proof.
 * The computed families are put in canonical form, and the script reports how many different convex
   geometries occur.  The expected number is 199572 (OEIS A224913).
"""
import sys, itertools
import numpy as np

step = int(sys.argv[1]) if len(sys.argv) > 1 else 1
X = np.loadtxt(sys.stdin, dtype=np.int64).reshape(-1, 5, 5)[::step].astype(float)
m = len(X)
X = np.concatenate([np.zeros((m, 1, 5)), X], 1)
pairs = list(itertools.combinations(range(6), 2))
powers = 1 << np.arange(6)
perm = np.array([[sum(1 << p[i] for i in range(6) if A >> i & 1) for A in range(64)]
                 for p in itertools.permutations(range(6))])

def angles(D):
    """arguments of all four complex roots z of z^2 f(z), f a trigonometric polynomial of degree <= 2"""
    c0, c1, s1, c2, s2 = np.moveaxis(D, -1, 0)
    lead = (c2 - 1j * s2) / 2
    lead = np.where(lead == 0, 1e-13, lead)
    co = np.stack([(c1 - 1j * s1) / 2, c0 + 0j, (c1 + 1j * s1) / 2, (c2 + 1j * s2) / 2], -1) / lead[..., None]
    M = np.zeros(D.shape[:-1] + (4, 4), complex)
    M[..., 0, :] = -co
    M[..., 1, 0] = M[..., 2, 1] = M[..., 3, 2] = 1
    return np.angle(np.linalg.eigvals(M))

found = set(); bad = 0
for lo in range(0, m, 2000):
    Y = X[lo:lo + 2000]
    D = np.stack([Y[:, i] - Y[:, j] for i, j in pairs], 1)
    a = np.sort(angles(D).reshape(len(Y), -1), 1)      # superset of the critical angles; extra ones do no harm
    a = np.concatenate([a, a[:, :1] + 2 * np.pi], 1)
    gap = np.diff(a, axis=1)
    t = (a[:, 1:] + a[:, :-1]) / 2
    B = np.stack([np.ones_like(t), np.cos(t), np.sin(t), np.cos(2 * t), np.sin(2 * t)], -1)
    V = np.einsum('gtk,gik->gti', B, Y)
    low = ((V[:, :, None, :] <= V[:, :, :, None]) * powers).sum(-1)      # {j : f_j <= f_i}
    for g in range(len(Y)):
        P = set(low[g][gap[g] > 1e-9].ravel().tolist()) | {0}
        S = set(P)
        while True:
            N = {x & y for x in S for y in P} - S
            if not N: break
            S |= N
        A = np.fromiter(S, int)
        ok = 63 in S and all(C == 63 or any(not C >> i & 1 and (C | 1 << i) in S for i in range(6)) for C in S)
        if not ok: bad += 1; continue
        found.add(int(np.bitwise_or.reduce(np.uint64(1) << perm[:, A].astype(np.uint64), 1).min()))
print("lines", m, " not a convex geometry", bad, " different convex geometries", len(found))
