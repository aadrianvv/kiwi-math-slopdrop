#!/usr/bin/env python3
"""Independent scale and indexing check: exact coefficients vs raw permutations.
Not used in the proof. Standard-library Python; run without -O.
"""
from itertools import permutations, product
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from math import factorial, prod

N = 8
counts = Counter()
for m in range(1,N+1):
    for p in permutations(range(m)):
        top, hits = [], []
        for t, v in enumerate(p,1):
            j = bisect_left(top, v)
            if j == len(top):
                top.append(v)
                hits.append(t)
            else:
                top[j] = v
        # The last creation must occur at the last atom of the prefix.
        if hits[-1] == m:
            gaps = tuple(b-a-1 for a,b in zip(hits,hits[1:]))
            counts[gaps] += 1

def compositions(d, length):
    if not length:
        if not d:
            yield ()
    else:
        for i in range(d+1):
            for tail in compositions(d-i, length-1):
                yield (i,)+tail

def coeff(gaps):
    """Coefficient of prod_l gap_l ^ gaps[l] in the stripped determinant."""
    k=len(gaps)+1
    # Allocate each variable's power among all rows whose argument contains it.
    total = Fraction()
    for parts in product(*(list(compositions(d,l+1)) for l,d in enumerate(gaps))):
        rowpowers = [sum(block[i] for block in parts[i:]) for i in range(k)]
        den = prod(factorial(r) for block in parts for r in block)
        # Exact determinant of [1/(r_i + 1-i+j)!]; Gaussian elimination.
        a = [[Fraction(1,factorial(t)) if (t:=r+1-i+j)>=0 else Fraction()
              for j in range(k)] for i,r in enumerate(rowpowers)]
        det = Fraction(1,den)
        for i in range(k):
            pivot = next((j for j in range(i,k) if a[j][i]), None)
            if pivot is None:
                det=Fraction()
                break
            if pivot != i:
                a[i],a[pivot] = a[pivot],a[i]
                det=-det
            det *= a[i][i]
            for j in range(i+1,k):
                ratio = a[j][i]/a[i][i]
                for h in range(i+1,k):
                    a[j][h] -= ratio*a[i][h]
        total += det
    return total

checked=0
for k in range(1,N+1):
    for m in range(k,N+1):
        for gaps in compositions(m-k,k-1):
            # For a unit-rate Poisson stream with iid continuous marks the
            # joint time density at the hitting ranks has Poisson factors
            # prod (delta_l ^ gaps[l] / gaps[l]!) after stripping exp(-x_k).
            expected = Fraction(counts[gaps], factorial(m)*prod(factorial(r) for r in gaps))
            actual = coeff(gaps)
            assert actual == expected, (k,m,gaps,actual,expected)
            checked+=1
print("Raw permutations:",sum(factorial(m) for m in range(1,N+1)))
print("All hitting profiles checked:",checked)

