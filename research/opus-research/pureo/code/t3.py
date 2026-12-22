import sys, time
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from dprime import *
from math import comb
AMAX = int(sys.argv[1])
def multisets(maxm, budget, minm=2):
    # multisets of m in [2,maxm] nonincreasing with sum C(m+1,2) <= budget
    def rec(top, b, cur):
        yield list(cur)
        for m in range(min(top, maxm), 1, -1):
            c = comb(m + 1, 2)
            if c <= b:
                cur.append(m); yield from rec(m, b - c, cur); cur.pop()
    yield from rec(maxm, budget, [])
tot = ok = 0; t0 = time.time()
for K in range(3, 60):
    for k in range(2, 60):
        A = K * k + comb(k, 2)
        if A > AMAX: continue
        n = K + k
        maxm = min(K - 1, k)
        for ms in multisets(maxm, A):
            if not ms: continue
            ones = A - sum(comb(m + 1, 2) for m in ms)
            mlist = ms + [1] * ones
            J = max(mlist) - 1
            if J < 1 or K < J + 2 or J + 1 > k: continue
            b = len(mlist)
            if b < k // 2 + comb(J, 2) + J: continue
            good = True
            for i in range(1, J + 1):
                B = sum(1 for m in mlist if m >= i + 1)
                Ri = sum(m - i for m in mlist if m > i)
                if Ri - k > comb(B, 2) - i * B: good = False; break
            if not good: continue
            tot += 1
            sizes = [K] + [m + 1 for m in mlist]
            chains, _ = dprime(n, sizes)
            check_chains(chains, n, sizes)
            if n <= 26:
                G, fl = build_gamma(chains, n, sizes); check_gamma(G, n, sizes)
            ok += 1
print("numeric data satisfying Lemma-1 hypotheses:", tot, "all passed:", ok, time.time() - t0)
