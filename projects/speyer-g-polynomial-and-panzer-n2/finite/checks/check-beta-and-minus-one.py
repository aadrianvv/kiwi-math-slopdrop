"""Independent invariants of scorer output: g(-1) = -1 for connected M, and g_1 = beta(M) computed
from the binary rank function. argv: catalogue n r scorer_output nbeta"""
import sys
cat, n, r, out, nb = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
A = [list(map(int, l.split())) for l in open(cat) if l.strip()]
G = [list(map(int, l.split())) for l in open(out) if l.strip()]
assert len(A) == len(G), (len(A), len(G))
d = min(r, n - r)
bad_m1 = sum(1 for g in G if sum((-1) ** (i + 1) * g[i] for i in range(d)) != -1)
def beta(cols):
    n = len(cols); span = [None] * (1 << n); span[0] = (0, [])  # (rank, reduced basis)
    tot = 0
    rk = [0] * (1 << n)
    basis = [None] * (1 << n); basis[0] = []
    for S in range(1, 1 << n):
        j = (S & -S).bit_length() - 1; T = S & (S - 1)
        b = basis[T]; v = cols[j]
        for x in b: v = min(v, v ^ x)
        if v: basis[S] = b + [v]; rk[S] = rk[T] + 1
        else: basis[S] = b; rk[S] = rk[T]
        tot += (-1) ** bin(S).count('1') * rk[S]
    return (-1) ** rk[-1] * tot
bad_b = 0
for k in range(min(nb, len(A))):
    if beta(A[k]) != G[k][0]: bad_b += 1; print('beta mismatch', A[k], G[k])
print(f'{len(G)} vectors: g(-1) != -1 in {bad_m1}; beta checked on {min(nb,len(A))}, mismatches {bad_b}')
