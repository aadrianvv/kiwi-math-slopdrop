"""Finite bridge for the exact onset proof. Uses only Python's standard library."""
from fractions import Fraction
from functools import lru_cache

def valuation_factorial_2(n):
    return n - n.bit_count()

def kappa(n):
    return valuation_factorial_2(n - 1)

@lru_cache(None)
def prob(d, t):
    if t <= 0:
        return Fraction(1)
    return max([prob(d, t-d)] +
               [prob(a, t-a) + prob(d-a, t-(d-a))
                for a in range(1, d//2+1)]) / 2

cases = []
triple_count = 0
for q in range(1, 64):
    for e in range(q+1, 2*q):
        d = e+q
        b = 2*q-e
        L = (3*q+1)//2
        for k in range(kappa(d), kappa(e)+e-q):
            triple_count += 1
            r = k-q
            if (r-b >= kappa(q) and r <= kappa(q)+q and
                valuation_factorial_2(L-1) < r-b):
                continue
            ratio = prob(q, k+e) / prob(q, k)
            assert ratio <= Fraction(q, d), (q, e, k, ratio)
            cases.append((q,e,k,str(ratio),str(Fraction(q,d))))
assert triple_count == 29
assert [(q,e,k) for q,e,k,_,_ in cases] == [
    (3,5,4), (5,9,10), (11,21,26), (11,21,27)
]
for row in cases: print(*row)
