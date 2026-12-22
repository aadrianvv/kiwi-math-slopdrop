from fractions import Fraction as Q
from math import isqrt, factorial
D = 10**6
b, delta = Q(3,5), Q(2401,14400)
c = delta/2-delta**2/4
U = Q(0)
for k in (1,3,5,7):
    for l in range(11):
        N = 36*k*k+25*l*l
        q = Q(N,36)
        s = Q(isqrt(N*D**2)//6,D)
        t = Q(13,4)*s-Q(3,4)
        t -= (t+Q(1,2))//1
        x = Q(3141593,D)*t
        p = sum(Q((-1)**j,factorial(2*j))*x**(2*j) for j in range(7))
        U += (2 if l == 0 else 4) * c * (abs(p)+Q(1,50000))**2/(q*s)
assert U < Q(51,1000)
assert 16*b**3*delta**2*(1-Q(22,7)**2/24**2) > Q(94,1000)
assert 16*c*Q(6,5)**3/(2*10**2) < Q(11,1000)
assert 2*c*(Q(1,9**3)+Q(1,4*9**2)+Q(12,5)*(Q(1,9**2)+Q(1,2*9))) < Q(26,1000)
print(float(U))
