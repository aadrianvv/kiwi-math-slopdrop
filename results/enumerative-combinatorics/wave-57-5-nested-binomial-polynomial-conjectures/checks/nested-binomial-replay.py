from math import comb
from sympy import symbols, expand, legendre
x=symbols('x')
def coefficients(t,d):
    vals=[comb(comb(i,t),d) for i in range(t*d+1)]
    a=[]
    while vals:
        a.append(vals[0])
        vals=[b-a for a,b in zip(vals,vals[1:])]
    return a
def shift(a):
    N=len(a)-1
    return [sum((-1)**(N-k-j)*comb(N-k,j)*a[k] for k in range(N-j+1)) for j in range(N+1)]
assert shift(coefficients(3,8))[:3]==[1,140,20485]
assert 20485-140**2==885
for t in range(2,13):
    f=sum(a*x**(2*t-k) for k,a in enumerate(coefficients(t,2)))
    assert expand(2*f-x**t*(legendre(t,1+2/x)-1))==0
for t in range(1,13):
    for d in range(1,14):
        h=shift(coefficients(t,d))
        occupied=[i for i,a in enumerate(h) if a]
        r=h[occupied[0]:occupied[-1]+1]
        assert (r==r[::-1])==(t%2==0 or min(t,d)==1)
print('156 exact symmetry grid checks, 11 two-edge identities, and explicit log-concavity witness passed.')
