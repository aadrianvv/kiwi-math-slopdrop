"""Exact integer check of condition (T) of Tsuchiya's Proposition 2.7 for all 3 <= d <= D and all 1 <= r <= d-2 with d-r odd.
  python verify_small.py D"""
import sys
from flint import fmpz_poly
D = int(sys.argv[1]); bad = []; cnt = 0
for d in range(3, D + 1):
    lo = d//2                                  # ceil((d-1)/2)
    P = fmpz_poly([1])
    for j in range(d): P *= fmpz_poly([lo - j, 1])   # (z+lo)(z+lo-1)...(z+lo-d+1)
    C = [P.coeffs()]
    for i in range(lo + 1, d):                 # multiply by z+i, divide by z+i-d
        P = P*fmpz_poly([i, 1]); q, rem = divmod(P, fmpz_poly([i - d, 1])); assert rem == 0
        P = q; C.append(P.coeffs())
    for r in range(1, d - 1):
        if (d - r) % 2 == 0: continue
        c = [row[r] for row in C]; m = len(c)  # c[j] = C^d_{r,lo+j}, j = 0..m-1, i = d-1 last
        N = min(c[:m - 1]); cnt += 1
        T = m - 1                              # smallest j0 with c nondecreasing from c[j0-1] on
        if c[T] < c[T - 1]: bad.append((d, r)); continue
        while T > 1 and c[T - 1] >= c[T - 2]: T -= 1
        # any t in T..m-1 is allowed
        ok = False; mn = None; mx = None
        for t in range(1, m):
            v = c[t - 1]; mn = v if mn is None else min(mn, v); mx = abs(v) if mx is None else max(mx, abs(v))
            if t >= T and mn == N == -mx: ok = True; break
        if not ok: bad.append((d, r))
print("d <=", D, "pairs", cnt, "failures", bad)
