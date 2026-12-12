"""Finite checks for the slice formulas. Run with Python 3."""
from fractions import Fraction as F
from math import prod
from random import Random


def probabilities(y):
    p = [F(1)]
    for v in y:
        p = [a*(1-v)+b*v for a, b in zip(p+[0], [0]+p)]
    return p


def check(y, r):
    # r = exp(-s)
    m, k = len(y), int(sum(y))
    den = [1-v+r*v for v in y]
    x = [r*v/d for v,d in zip(y, den)]
    V = sum(v*(1-v) for v in y)
    tilt = r**k/prod(den)
    p = probabilities(y)
    H = sum(p[j]*r**(j-k) for j in range(k, m+1))
    L = sum(probabilities(x)[k:])
    assert L == H*tilt
    B = sum(v*(1-x[i])*probabilities(y[:i]+y[i+1:])[k-1]
            for i,v in enumerate(y))
    slope = sum(v*(1-v)*probabilities(x[:i]+x[i+1:])[k-1]
                for i,v in enumerate(x))
    assert slope == B*tilt
    assert r>1 or 2*B>=p[k]*V
    # Eliminate the first m-1 columns of the derivative matrix.
    d = [r/t**2 for t in den]
    J = prod(d[:-1])*(x[-1]*(1-x[-1])+sum(
        d[-1]/d[i]*x[i]*(1-x[i]) for i in range(m-1)))
    assert J == V*tilt**2/r**(2*k-m)


rng = Random(112358)
for m in range(3, 13):
    for trial in range(25):
        while True:
            y = [F(rng.randrange(1,100),100) for _ in range(m-1)]
            last = (m+1)//2-sum(y)
            if 0<last<1:
                break
        for r in [F(2), F(1), F(2,3), F(1,100)]:
            check(y+[last], r)
print("1000 exact slice checks passed")
