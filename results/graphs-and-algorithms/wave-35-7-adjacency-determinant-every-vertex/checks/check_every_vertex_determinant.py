#!/usr/bin/env python3
"""Replay for Wave 35.7 (added in the 2026-12 verification campaign).

1. The witness C_26(1,3,5,6,8): A C = 10 I for the stated sequence c, det A = -12500 and every
   vertex-deleted determinant equals -12500 (exact integer Bareiss elimination).
2. Exhaustive search over all simple undirected circulants C_n(S), S a subset of {1..floor(n/2)},
   for 2 <= n <= 26: det A(G - v) = det A(G) != 0 (one v suffices by vertex-transitivity).
   Sound modular rejection: with eigenvalues l_j = f(w^j) over F_q (q prime, q = 1 mod n),
   n det A(G-0) = sum_j prod_{k != j} l_k and det A = prod_k l_k hold mod q, so a mask with
   sum_j prod_{k!=j} l_k != n prod_k l_k (mod q) fails over Z.  Survivors of three primes are
   re-checked by exact determinants.  Since 2n(n-1)^(n/2) is below the product of the three
   primes (about 1e27), the congruences already decide det A != 0 and the equality exactly.
3. The one-vertex property for every order 6 <= n <= 30 by the seeds and the pendant-path step.
Expected output ends with "ALL CHECKS PASSED"; runtime about one minute.
"""
import itertools
import numpy as np
import networkx as nx

def det(M):
    """Exact determinant of an integer matrix (fraction-free Bareiss)."""
    M = [list(map(int, r)) for r in M]
    n = len(M)
    if n == 0:
        return 1
    sign, prev = 1, 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    M[k], M[i] = M[i], M[k]
                    sign = -sign
                    break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]

def circ(n, S):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in S:
            A[i][(i + s) % n] = A[i][(i - s) % n] = 1
    return A

def minor(A, v):
    return [[A[i][j] for j in range(len(A)) if j != v] for i in range(len(A)) if i != v]

# ---- 1. the witness
n, S = 26, (1, 3, 5, 6, 8)
A = circ(n, S)
half = [10, 3, -10, -9, 4, 15, 6, -9, -10, -1, 6, 5, -2, -5]
c = [half[i] if i <= 13 else half[26 - i] for i in range(26)]
C = [[c[(i - j) % n] for j in range(n)] for i in range(n)]
AC = np.array(A, dtype=object).dot(np.array(C, dtype=object))
assert (AC == 10 * np.eye(n, dtype=int)).all(), "A C != 10 I"
dA = det(A)
assert dA == -12500, dA
assert all(det(minor(A, v)) == dA for v in range(n))
G = nx.from_numpy_array(np.array(A))
assert nx.is_connected(G) and not nx.is_bipartite(G)
print("witness C_26(1,3,5,6,8): A C = 10 I, det = -12500 = every vertex-deleted determinant")

# ---- 2. exhaustive circulant search
def primes_1_mod(n, count, start=10**9):
    out, q = [], start - (start % n) + 1
    while len(out) < count:
        if q > 2 and all(q % p for p in range(2, int(q ** 0.5) + 1)):
            out.append(q)
        q += n
    return out

def prim_root_of_unity(n, q):
    # factor q-1 by trial division
    m, fac = q - 1, []
    p = 2
    while p * p <= m:
        if m % p == 0:
            fac.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        fac.append(m)
    for g in range(2, q):
        if all(pow(g, (q - 1) // p, q) != 1 for p in fac):
            return pow(g, (q - 1) // n, q)

def survivors(n):
    D = list(range(1, n // 2 + 1))
    masks = np.arange(1, 1 << len(D), dtype=np.int64)
    alive = np.ones(len(masks), dtype=bool)
    nonzero = np.zeros(len(masks), dtype=bool)
    qs = primes_1_mod(n, 3)
    # |det| <= (n-1)^(n/2) (Hadamard) and |n(det A(G-0) - det A)| < 2n(n-1)^(n/2) < prod(qs):
    # the three congruences decide both conditions exactly.
    assert 2 * n * (n - 1) ** (n / 2) < qs[0] * qs[1] * qs[2]
    for q in qs:
        w = prim_root_of_unity(n, q)
        lam = np.zeros((len(masks), n), dtype=np.int64)
        for b, s in enumerate(D):
            on = ((masks >> b) & 1).astype(bool)
            for j in range(n):
                term = (pow(w, j * s, q) + (pow(w, -j * s % n, q) if 2 * s != n else 0)) % q
                lam[on, j] = (lam[on, j] + term) % q
        pre = np.ones((len(masks), n + 1), dtype=np.int64)
        for j in range(n):
            pre[:, j + 1] = pre[:, j] * lam[:, j] % q
        suf = np.ones((len(masks), n + 1), dtype=np.int64)
        for j in range(n - 1, -1, -1):
            suf[:, j] = suf[:, j + 1] * lam[:, j] % q
        tot = np.zeros(len(masks), dtype=np.int64)
        for j in range(n):
            tot = (tot + pre[:, j] * suf[:, j + 1] % q) % q
        alive &= (tot == n * pre[:, n] % q)
        nonzero |= (pre[:, n] != 0)
    alive &= nonzero
    return [tuple(D[b] for b in range(len(D)) if m >> b & 1) for m in masks[alive]]

found = {}
for n in range(2, 27):
    hits = []
    for S in survivors(n):
        A = circ(n, S)
        dA = det(A)
        if dA != 0 and det(minor(A, 0)) == dA:
            hits.append((S, dA))
    if hits:
        found[n] = hits
assert list(found) == [26], found
hits = found[26]
assert len(hits) == 12 and all(d == -12500 for _, d in hits)
units = [a for a in range(1, 26) if np.gcd(a, 26) == 1]
def orbit(S):
    return {tuple(sorted({min(a * s % 26, 26 - a * s % 26) for s in S})) for a in units}
orbits = {frozenset(orbit(S)) for S, _ in hits}
assert len(orbits) == 2 and all(len(o) == 6 for o in orbits)
assert (3, 4, 7, 8, 9) in orbit((3, 4, 7, 8, 9)) and any((1, 3, 5, 6, 8) in o for o in orbits) and any((3, 4, 7, 8, 9) in o for o in orbits)
import sympy
cp = [sympy.Matrix(circ(26, S)).charpoly().as_expr() for S in [(1, 3, 5, 6, 8), (3, 4, 7, 8, 9)]]
assert sympy.expand(cp[0] - cp[1]) != 0
print("circulants of order <= 26: the all-vertices property occurs first at n = 26, in 12 masks,"
      " two multiplier orbits of size 6 with different characteristic polynomials; det = -12500")

# ---- 3. one-vertex property in every order 6..30
def adj(n, edges):
    A = [[0] * n for _ in range(n)]
    for a, b in edges:
        A[a][b] = A[b][a] = 1
    return A
seed6 = [(i, j) for i in range(1, 6) for j in range(i + 1, 6)] + [(0, 1), (0, 2)]
seed7 = [(0, 1), (0, 4), (0, 5), (1, 6), (2, 4), (2, 6), (3, 5), (3, 6), (4, 5), (4, 6)]
graphs = {6: (6, seed6, 0), 7: (7, seed7, 1)}
for m in range(8, 31):
    k, E, v = graphs[m - 2]
    u = 0 if v != 0 else 1                      # any vertex other than the distinguished one
    graphs[m] = (k + 2, E + [(u, k), (k, k + 1)], v)
for m, (k, E, v) in sorted(graphs.items()):
    A = adj(k, E)
    G = nx.Graph(E)
    assert G.number_of_nodes() == k and nx.is_connected(G)
    dA = det(A)
    assert dA != 0 and det(minor(A, v)) == dA and dA % 2 == 0, (m, dA)
print("one-vertex property: connected examples for every order 6..30 (seed determinants 4 and -4)")
print("ALL CHECKS PASSED")
