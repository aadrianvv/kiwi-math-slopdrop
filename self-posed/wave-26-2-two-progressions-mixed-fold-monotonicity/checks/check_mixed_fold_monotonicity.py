"""Sanity check for Wave 26.2 (added in the 2026-12 verification campaign).

1. Exhaustive: for every A = q*[0,a] U (B + q*[0,c]) (two same-step progressions with
   step q and integer offset B, i.e. b = B/q after scaling; this covers every rational b
   with denominator dividing q, overlaps included) with 0 <= a <= c <= 5, 1 <= q <= 6,
   -q*(c+3) <= B <= q*(c+3), and every 1 <= k <= 9, check that |(k-s)A - sA| is
   nondecreasing for s = 0..floor(k/2).
2. The different-step counterexample A = {0,5} U {36,38,40}, k = 8: counts 241,302,315,314,315.
Exact integer arithmetic; standard library only.
"""

def fold(A, r, s):
    S = {0}
    for _ in range(r):
        S = {x + y for x in S for y in A}
    for _ in range(s):
        S = {x - y for x in S for y in A}
    return S

def counts(A, k):
    return [len(fold(A, k - s, s)) for s in range(k // 2 + 1)]

cases = 0
for a in range(6):
    for c in range(a, 6):
        for q in range(1, 7):
            for B in range(-q * (c + 3), q * (c + 3) + 1):
                A = sorted({q * i for i in range(a + 1)} | {B + q * j for j in range(c + 1)})
                for k in range(1, 10):
                    v = counts(A, k)
                    assert all(x <= y for x, y in zip(v, v[1:])), (a, c, q, B, k, v)
                    cases += 1
ce = [len(fold([0, 5, 36, 38, 40], 8 - s, s)) for s in range(5)]
assert ce == [241, 302, 315, 314, 315], ce
print(f"{cases} same-step (A,k) cases monotone; different-step counterexample counts {ce}")
