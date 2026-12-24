#!/usr/bin/env python3
"""Exact check of (11) and (12) in The common limit for online random-weight spanning trees.
Pure Python; run without -O. No sampling or floating-point comparisons.
"""
from fractions import Fraction as Q
from itertools import permutations, product
from collections import Counter

class Poly(dict):
    # Dehomogenize the known degree-14 polynomial by u=1. Keys are (v,w) powers.
    def __init__(self, x):
        if isinstance(x, int):
            x = {(0, 0): x}
        super().__init__((k, c) for k, c in x.items() if c)

    def __add__(self, other):
        p = Counter(self)
        p.update(Poly(other))
        return Poly(p)

    __radd__ = __add__

    def __mul__(self, other):
        p = Counter()
        for (a, b), x in self.items():
            for (c, d), y in Poly(other).items():
                p[a+c, b+d] += x*y
        return Poly(p)

    __rmul__ = __mul__

    def __sub__(self, other):
        return self + (-1)*other

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = Poly(1)
        for _ in range(n):
            out = out*self
        return out

    def at(self, v, w):
        return sum(c*v**a*w**b for (a,b), c in self.items())

def cyc(i,j,k):
    return [(i,j,k),(j,k,i),(k,i,j)]

def P(i,j,k):
    return (sum(a**3*b**2 for a,b,_ in permutations([i,j,k]))
            + 4*i*j*k*(i**2+j**2+k**2) + 10*i*j*k*(i*j+j*k+k*i))

def formula13(i,j,k):
    S = i+j+k
    D = (i+j)*(j+k)*(k+i)
    Gscaled = sum((D*S**2*(b+c)*(c+a))**2 for a,b,c in cyc(i,j,k))
    Rscaled = sum((a*((a+b)*(b+c)*S)**2 + b*((a+b)*(a+c)*S)**2
                   - (a+b)*D**2)**2 for a,b,c in cyc(i,j,k))
    return 371000*Gscaled - 914000*P(i,j,k)*D**2*S**3 - 208849*Rscaled

v = Poly({(1,0): 1})
w = Poly({(0,1): 1})
f = formula13(Poly(1), 1+v, 1+v+w)
assert all(a+b <= 14 and c > 0 for (a,b), c in f.items())
zero = [(14-a-b,a,b) for a in range(15) for b in range(15-a) if (a,b) not in f]
assert len(f) == 117 and len(zero) == 3
print("Degree 14, positive:", len(f), "zero:", zero, "minimum positive:", min(f.values()))

# Independent interpolation check against the unexpanded rational expressions.
# Clear (11) with i*j*k*D^2*S^2 (degree after multiplication: 9).
# Clear the comparison of (12) vs (13) with i*j*k*D^4*S^4
# (degree after multiplication: 17). With u=1, 18 nodes per variable
# suffice for polynomial identity in v,w. Homogeneity then restores u.
for b, c in product(range(18), repeat=2):
    i,j,k = 1,1+b,1+b+c
    D, S = (i+j)*(j+k)*(k+i), i+j+k
    G = W = E = Q(0)
    for x,y,z in cyc(i,j,k):
        d = Q(1,x)+Q(1,y)-Q(1,x+y)
        R = Q(x,(x+z)**2)+Q(y,(y+z)**2)-Q(x+y,S**2)
        G += Q(1,(x+y)**2)
        W += d*R
        E += R**2
    assert (2*G-W)*D**2*S == P(i,j,k)
    gamma = Q(457,1000)
    assert (2*gamma*W-(1+gamma)*G-gamma**2*E)*10**6*D**4*S**4 == f.at(b,c)
print("Identities (11), (13) vs (12) verified at all 18 x 18 interpolation nodes.")

