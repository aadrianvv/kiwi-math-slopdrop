"""Independent exact check of condition (T) of Tsuchiya's Prop. 2.7, plain Python integers, no shared code with the author.
C_{r,i} = [z^r] prod_{l=0}^{d-1}(z+i-l) = sum_{a+b=r} e1[a]*e2[b] built from two one-sided products:
  U_i(z) = (z+1)...(z+i) (indices 0..i-1 of l) and V_m(z) = z(z-1)...(z-m), m = d-1-i.
Also checks: M=N when d-r even; the largest admissible |positive value| ratio M/P (Lemma 5 of PROOF.md).
  python exact_T.py D        all d <= D, all 1<=r<=d-2
"""
import sys
from fractions import Fraction
D = int(sys.argv[1])
def polymul(p, q):
    # Kronecker substitution with signed coefficients
    b = max(max(map(abs, p)).bit_length() + max(map(abs, q)).bit_length() + min(len(p), len(q)).bit_length() + 2, 8)
    ev = lambda f: sum(c << (b*i) for i, c in enumerate(f))
    x = ev(p)*ev(q); out = []; mask = (1 << b) - 1; half = 1 << (b - 1)
    for _ in range(len(p) + len(q) - 1):
        c = x & mask
        if c >= half: c -= 1 << b
        out.append(c); x = (x - c) >> b
    assert x == 0
    return out
U = [[1]]
for i in range(1, D + 1):
    p = U[-1]; U.append([i*(p[j] if j < len(p) else 0) + (p[j-1] if j else 0) for j in range(len(p) + 1)])
V = [[0, 1]]
for m in range(1, D + 1):
    p = V[-1]; V.append([-m*(p[j] if j < len(p) else 0) + (p[j-1] if j else 0) for j in range(len(p) + 1)])
pairs = even = 0; bad = []; best = None; MP = []
for d in range(3, D + 1):
    lo = -((1 - d)//2)                       # ceil((d-1)/2)
    assert lo == (d - 1 + 1)//2
    rows = {i: polymul(U[i], V[d - 1 - i]) for i in range(d)}   # all 0<=i<=d-1
    assert all(len(rows[i]) == d + 1 and rows[i][d] == 1 for i in rows)
    for r in range(1, d - 1):
        C = {i: rows[i][r] for i in range(d)}
        assert all(C[i] == (-1)**(d - r)*C[d - 1 - i] for i in range(d))
        N = min(C[i] for i in range(lo, d - 1)); Mm = min(C[i] for i in range(1, d - 1))
        if (d - r) % 2 == 0:
            even += 1
            if N != Mm: bad.append(('even', d, r))
            continue
        pairs += 1
        ts = [t for t in range(lo + 1, d) if all(C[i] >= C[i-1] for i in range(t, d))
              and N == min(C[i] for i in range(lo, t)) == min(-abs(C[i]) for i in range(lo, t))]
        if not ts: bad.append(('odd', d, r))
        # M >= P, as in Lemma 5: first index of the final nonneg run
        t = 1 + max(i for i in range(lo, d) if C[i] < 0)
        P = max([C[i] for i in range(lo, t)] + [0])
        if P > 0:
            q = Fraction(-N, P)
            if best is None or q < best[0]: best = (q, d, r)
print("d<=%d: odd pairs %d, even pairs %d, failures %s, smallest M/P = %.6f at d=%d r=%d" % (D, pairs, even, bad, float(best[0]), best[1], best[2]))
