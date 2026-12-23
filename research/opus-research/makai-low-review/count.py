#!/usr/bin/env python3
"""The count of Theorem 3 from the definition: enumerate all 7^6 half words literally, combine halves; then the reach of the method."""
from itertools import product
from collections import Counter
dims = [2, 2, 1, 1, 1, 1, 0]
H = Counter()
for w in product(dims, repeat=6): H[sum(w)] += 1
assert sum(H.values()) == 7**6
W = Counter()
for a, x in H.items():
    for b, y in H.items(): W[a+b] += x*y
assert sum(W.values()) == 7**12
tot = 0
for a in range(13, 22): n = W[a]*2**(a-13); tot += n; print("a=%2d words %12d members %14d" % (a, W[a], n))
print("total", tot, "2^36 =", 2**36, "excess", tot-2**36, "ratio %.6f" % (tot/2**36)); assert tot == 69141616640 > 2**36
# reach: all (r,m,k); family sizes against 2^t
c = [1]; best = {}; small = []
for r in range(1, 61):
    n = [0]*(len(c)+2)
    for i, a in enumerate(c): n[i] += a; n[i+1] += 4*a; n[i+2] += 2*a
    c = n
    for m in range(0, 2*r+1):
        s = 0
        for k in range(m, 2*r+1):
            s += c[k] << (k-m); t = 4*r-m+(k > m)
            if s > 2**t: small.append((k+t, k, t, r, m)); best[k] = min(best.get(k, 999), t)
small.sort(); print("smallest d:", small[:4]); print("smallest k:", min(best), "with t =", best[min(best)], "| smallest t:", min(x[2] for x in small))
print("t reached per k:", {k: best[k] for k in sorted(best)[:12]})
lam = 2.0
for _ in range(200): lam = (2*lam**2+4*lam+1)**.25
print("lambda = %.8f, 2*(17/16)^(1/4) = %.6f" % (lam, 2*(17/16)**.25))
