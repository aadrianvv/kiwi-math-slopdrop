"""Rational upper sums for biased.md."""
from fractions import Fraction as F
from math import ceil

N, S0 = 1024, 10**10
def up(v):
    return F(ceil(v*S0), S0)

def H(t):
    return 1+5*t-3*t*t

def Q(t):
    return t**2/2+5*t**3/3-3*t**4/4

L = B = J = K0 = partial = 0
for j in range(N):
    x, y = F(j,N), F(j+1,N)
    r = y if j < N//2 else x
    g = Q(r)+Q(1-r)
    d = F(5,12)+(r-F(1,2))**2
    L += up((y*H(y)/g)**2/N)
    partial += up(1/(N*g))
    B = max(B, 2*(H(1-x)+F(1,N))*partial)
    J += up(1/(N*d*d))
    K0 += up(2/(N*d))
assert [ceil(v*1000) for v in (L,B,J,K0)] == [4241,4243,4254,4086]
print("All four degree bounds passed.")
