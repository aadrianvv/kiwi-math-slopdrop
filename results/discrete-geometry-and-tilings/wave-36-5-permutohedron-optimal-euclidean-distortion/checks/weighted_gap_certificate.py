"""SANITY-ONLY independent check (verification campaign 2026-12) for Wave 36.5.

For 2 <= n <= NMAX (default 6; pass a larger bound as argv[1], n=7 takes minutes)
it builds, on all n! permutations, the generator of the interchange process with rate
w_i = i(n-i) on the adjacent position swap s_i, and checks numerically that
  * its spectral gap is 2, with multiplicity n-1;
  * the gap eigenspace is spanned by g -> v(g^{-1}(a)), v(x) = x-(n+1)/2, a = 1..n;
  * the dual certificate  L_w - L_{w0} is positive semidefinite, where L_{w0} is the
    Laplacian of the matching g <-> g w0 (w0 = reversal), with kernel of dimension n
    (constants plus the gap eigenspace) -- this is the Poincare inequality
    sum_g |f(g w0)-f(g)|^2 <= sum_i w_i sum_g |f(g s_i)-f(g)|^2 used in PROOF.md;
  * the standard permutohedron (edge length normalised to 1) has distortion exactly
    sqrt(3n(n-1)/(2(n+1))), computed by brute force over all pairs (exact integers).
"""
import sys
import itertools
from fractions import Fraction
import numpy as np

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
for n in range(2, NMAX + 1):
    P = list(itertools.permutations(range(1, n + 1)))
    idx = {p: i for i, p in enumerate(P)}
    N = len(P)
    Lw = np.zeros((N, N))
    L0 = np.zeros((N, N))
    for p in P:
        i = idx[p]
        for s in range(n - 1):
            q = list(p)
            q[s], q[s + 1] = q[s + 1], q[s]
            j = idx[tuple(q)]
            w = (s + 1) * (n - s - 1)
            Lw[i, i] += w
            Lw[i, j] -= w
        j = idx[tuple(reversed(p))]
        L0[i, i] += 1
        L0[i, j] -= 1
    ev, V = np.linalg.eigh(Lw)
    assert abs(ev[0]) < 1e-8 and abs(ev[1] - 2) < 1e-8
    mult = int(np.sum(np.abs(ev - 2) < 1e-8))
    assert mult == n - 1 and (N == n or ev[n] > 2 + 1e-6)
    # position of label a in word p is p.index(a)+1
    B = np.array([[p.index(a) + 1 - (n + 1) / 2 for a in range(1, n + 1)] for p in P])
    E = V[:, np.abs(ev - 2) < 1e-8]
    assert np.allclose(E @ (E.T @ B), B) and np.linalg.matrix_rank(B) == n - 1
    em = np.linalg.eigvalsh(Lw - L0)
    assert em[0] > -1e-8 and int(np.sum(np.abs(em) < 1e-7)) == n
    # distortion of the standard permutohedron, by left-invariance compare e with h
    best = Fraction(0)
    for p in P:
        inv = sum(p[a] > p[b] for a in range(n) for b in range(a + 1, n))
        if inv == 0:
            continue
        pinv = [p.index(a) + 1 for a in range(1, n + 1)]  # coordinates of h = p
        sq = sum((x - a) ** 2 for a, x in zip(range(1, n + 1), pinv))
        best = max(best, Fraction(inv * inv * 2, sq))  # (graph dist / (euclid/sqrt2))^2
    assert best == Fraction(3 * n * (n - 1), 2 * (n + 1))
    print(f'n={n}: gap 2 (mult {mult}), eigenspace = span v(pos of label), '
          f'certificate PSD with kernel dim {n}, distortion^2 = {best}')
print('ALL CHECKS PASSED')
