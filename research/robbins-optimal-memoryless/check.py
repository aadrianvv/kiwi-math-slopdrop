#!/usr/bin/env python3
"""Integer certificate for the memoryless Robbins value, Python >=3.8."""
from math import isqrt

N = 2**17
W = 10**24
L = 40122836565 * (W // 10**10)  # lambda = L/W
b = [W//2] * N


def midpoints(b):
    # Yield floors of W*A(mid) and an underestimate of W*B(mid).
    # B loses <1+2*N*N integer units, including all inverse-tail floors.
    e = 0
    tail = [0]*N
    for i in range(N-1, 0, -1):
        e += W*W//(b[i]*i*(i+1))
        tail[i-1] = e
    d = 0
    for i,x in enumerate(b):
        t = 2*i+1
        k = d-x*i**3
        a = W+(x*t**3+8*k)//(3*N*t*t)
        r = (t*W*W+t*t*tail[i]*x*(i+1))//(2*N*x*(i+1))
        yield i, x, k, a, L+r
        d += x*(3*i*i+3*i+1)


# Proposal only. Nothing about the iteration's accuracy is assumed.
for _ in range(10):
    b = [isqrt(W*W*a//v) for _,_,_,a,v in midpoints(b)]

assert all(2*W <= 5*x <= 3*W for x in b)
s = sum(b)
m = 2*s-N*W
# M-1=m/(N*W); allow the tested profile not to have exactly unit mass.
sum_J = sum_U = max_resid = 0
for i,x,k,a,v in midpoints(b):
    # Each term in sum_J, sum_U rounds an exact cell integral down in units 1/W.
    p = max(1,i*(i+1))
    sum_J += W*(3*N*W*p + x*(2*i+1)*p + 2*k)//(3*N*N*x*p)
    sum_U += W*W//(N*x)
    # Upper bound in units 1/W on abs(c*B - A/c) at midpoint.
    lo = x*v//W - ((a+1)*W+x-1)//x
    hi = (x*(v+1+2*N*N)+W-1)//W - a*W//x
    max_resid = max(max_resid, -lo, hi)
max_resid += (3*W+N-1)//N  # within-cell Lipschitz allowance
# lower = J + lambda*(M-1)/2 - max(abs(residual))**2/4
lower = sum_J + L*m//(2*N*W) - (max_resid**2+4*W-1)//(4*W)
# upper = J + (M-1)*U
upper = sum_J+N + (m*(sum_U+(N if m>=0 else 0))+N*W-1)//(N*W)
assert lower < upper
print("cells",N,"scale",W,"lambda numerator",L)
print("mass error numerator over N*scale",m)
print("maximum residual bound, scale units",max_resid)
print("lower and upper, scale units",lower,upper)
assert 232659907645*W < 10**11*lower < 10**11*upper < 232659907659*W

