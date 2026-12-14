"""Exact finite inequalities used in the density correction, section 6."""
from fractions import Fraction as F
from math import factorial

for d in range(3, 20):
    a = F(2, d-1)
    q = 1+a
    D = d*d
    A = F((d+1)**2, 2)
    z_lower = F(1, 2**(d-1)) * (F(1,d) - F(1,d+1) + F(1,4*(d+2)))
    y_lower = (1 + F((d+1)*(d-1),2)/(A+1)
               + F(d*(d+1)*(d-1)**2,4)/((A+1)*(A+2))) / A
    pos = q*a*D/(D+d*q) * z_lower*y_lower
    neg = F(1)
    for j in range(1, D+1):
        neg *= F(j)/(j + d*q)
    neg /= D
    assert (pos/neg)**(d-1) > d**(D+1)
print("Strict positivity checked in dimensions 3 through 19.")
d = 20
assert d**(d+2) > 2**d * factorial(d+2) * (d+3)
print("Base of the monotone bound at d=20 checked.")
