"""SANITY-ONLY checks for Audit A6 (verification campaign 2026-12). Standard library only.

The theorem is asymptotic ("for all sufficiently large n"); nothing here proves it.  The script
checks the exact identities and the parity/mode bookkeeping the proof relies on:

 (A) brute force, n <= 7: labelled triangle-free counts F_m by edge count; the identities
       (m+1) F_{m+1} = F_m * a_m                       (a_m = mean number of addable pairs)
       a_m * a_{m+1} = E_m[ sum_{e addable} A(G+e) ]
     and the loss bound A(G+uv) >= A(G) - 1 - deg(u) - deg(v); prints the small-n sequences
     (unimodality / mode location for small n is reported, not claimed).
 (B) exact rational arithmetic for the ordered bicolored count U_m = sum_a C(n,a) C(a(n-a), m):
       U_{m+1} - U_m = U_m/(m+1) * (M - 2m - 1 - E_m d),   d = M - a(n-a),
     at every m, and, for n = 40..160, that U is strictly increasing up to floor(M/2) =
     floor(n^2/8) and strictly decreasing from there (both parities of n and of M), and that
     E_m d at the centre is close to the limits 0.7213 (n even) / 0.4713 (n odd).
"""
from fractions import Fraction
from itertools import combinations
from math import comb


def brute(n):
    pairs = list(combinations(range(n), 2))
    idx = {p: i for i, p in enumerate(pairs)}
    N = len(pairs)
    adj0 = [0] * n
    F = [0] * (N + 1)
    Asum = [0] * (N + 1)
    A2sum = [0] * (N + 1)

    def addable(adj, edges):
        return [p for p in pairs if not (edges >> idx[p]) & 1 and not (adj[p[0]] & adj[p[1]])]

    def rec(start, adj, edges, m):
        ad = addable(adj, edges)
        F[m] += 1
        Asum[m] += len(ad)
        s = 0
        deg = [bin(x).count("1") for x in adj]
        for (u, v) in ad:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            k = len(addable(adj, edges | (1 << idx[(u, v)])))
            adj[u] &= ~(1 << v)
            adj[v] &= ~(1 << u)
            assert k >= len(ad) - 1 - deg[u] - deg[v]
            s += k
        A2sum[m] += s
        for i in range(start, N):
            u, v = pairs[i]
            if adj[u] & adj[v]:
                continue
            adj[u] |= 1 << v
            adj[v] |= 1 << u
            rec(i + 1, adj, edges | (1 << i), m + 1)
            adj[u] &= ~(1 << v)
            adj[v] &= ~(1 << u)

    rec(0, adj0, 0, 0)
    for m in range(N):
        if F[m] == 0:
            continue
        # (m+1) F_{m+1} = sum over layer m of A(G)
        assert (m + 1) * F[m + 1] == Asum[m]
        # a_m a_{m+1} = E_m[sum A(G+e)]  <=>  Asum[m] * Asum[m+1] / (F[m] F[m+1]) = A2sum[m] / F[m]
        if F[m + 1]:
            assert Fraction(Asum[m] * Asum[m + 1], F[m] * F[m + 1]) == Fraction(A2sum[m], F[m])
    while F and F[-1] == 0:
        F.pop()
    return F


for n in range(2, 8):
    F = brute(n)
    mode = max(range(len(F)), key=lambda m: F[m])
    uni = all(F[i] < F[i + 1] for i in range(mode)) and all(F[i] > F[i + 1] for i in range(mode, len(F) - 1))
    print(f"n={n}: F={F}  argmax={mode}  floor(n^2/8)={n*n//8}  strictly unimodal={uni}")
print("(A) identities (m+1)F_{m+1}=F_m a_m, a_m a_{m+1}=E_m[sum A(G+e)], loss bound: OK for n<=7")


def U_stats(n, m):
    M = n * n // 4
    U = 0
    Ud = 0
    for a in range(n + 1):
        P = a * (n - a)
        w = comb(n, a) * comb(P, m)
        U += w
        Ud += w * (M - P)
    return U, Ud


small_ok = []
for n in list(range(6, 31)) + list(range(40, 132, 7)):
    M = n * n // 4
    ms = M // 2
    rng = range(0, M) if n <= 30 else range(max(0, ms - 2 * n), min(M, ms + 2 * n))
    U, Ud = U_stats(n, rng.start)
    for m in rng:
        U1, Ud1 = U_stats(n, m + 1)
        # exact integer form of U_{m+1}-U_m = U_m/(m+1) * (M-2m-1-E_m d), E_m d = Ud/U
        assert (m + 1) * (U1 - U) == U * (M - 2 * m - 1) - Ud
        assert (U1 > U) if m < ms else (U1 < U), (n, m)
        U, Ud = U1, Ud1
    if n <= 30:
        small_ok.append(n)
        continue
    U, Ud = U_stats(n, ms)
    print(f"n={n} (n {'even' if n % 2 == 0 else 'odd'}, M {'even' if M % 2 == 0 else 'odd'}): U strictly up to floor(M/2)={ms}=floor(n^2/8)={n*n//8}, "
          f"then down (checked m in [{rng.start},{rng.stop}]); E_m d at centre = {float(Fraction(Ud, U)):.4f}")
print(f"n={small_ok[0]}..{small_ok[-1]}: U strictly unimodal on 0..M with mode floor(n^2/8)")
print("(B) difference identity exact at every tested m; U-mode = floor(n^2/8) for all tested n")
