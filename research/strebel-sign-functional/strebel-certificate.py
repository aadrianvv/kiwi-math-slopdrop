"""Exact-integer certificate for the Strebel functional. Python 3; no dependencies."""
from fractions import Fraction as F

def step_data(N, D):
    t = [(2*D*42**k)//(36**k+49**k) for k in range(2*N+1)]
    def weight(i,j):
        a = t[abs(i-j)]
        return (a*(2*D*a+t[i]*t[abs(j)]))//(4*D**2)
    # Fold to nonnegative indices for an even vector.
    return [[weight(i,0)] + [weight(i,j)+weight(i,-j)
             for j in range(1,N+1)] for i in range(N+1)]

def times(W,v):
    return [sum(a*b for a,b in zip(row,v)) for row in W]

def atan(q):
    z = sum(F((-1)**k,(2*k+1)*q**(2*k+1)) for k in range(30))
    return z, z+F(1,61*q**61)

N = 450
D = 10**36
W = step_data(N,D)
v = [D]+[0]*N
for _ in range(260):
    y = times(W,v)
    v = [D*x//y[0] for x in y]
assert v[0]==D and min(v)>=0
assert 2*sum(v)-v[0] < 30*D

y = times(W,v)
# Folded l^1 residual, before replacing the rounded kernel and step.
assert 2*sum(abs(D*a-y[0]*b) for a,b in zip(y,v))*10**22 < D**3
q = F(7,6)
tail = sum(v[abs(j)]*q**(-2*(N-j)) for j in range(-N,N+1))
assert tail*10**20 < D

# log(7/6) = 2 atanh(1/13). Geometric upper bound on the remaining tail.
h = sum(F(2,(2*k+1)*13**(2*k+1)) for k in range(18))
H = h+F(3,37*13**37)
assert F(15,100)<h<H<F(155,1000)
a,A = atan(5)
b,B = atan(239)
pi_low,pi_high = 16*a-4*B,16*A-4*b
assert pi_low>F(314,100)
L = h*y[0]/D**2
U = H*y[0]/D**2
assert L>F(124,100)
err = F(5,10**18)
assert 2*(L-err)/pi_high > F(79106915772449275,10**17)
assert 2*(U+err)/pi_low  < F(79106915772449276,10**17)
print("0.79106915772449275 < norm < 0.79106915772449276")
