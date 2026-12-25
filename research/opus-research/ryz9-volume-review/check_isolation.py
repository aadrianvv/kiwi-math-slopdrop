# exact: in dimension N=n+2, gcd(C_p^{N/2-1}, C_l^{N/2-1}) = 1 (away from x=0) for l<=80, l!=p, p from Theorem A of ryz19-dims
from flint import fmpq, fmpq_poly
def geg(L,N):
    al=fmpq(N-2,2); x=fmpq_poly([0,1]); P=[fmpq_poly([1]),2*al*x]
    for l in range(2,L+1): P.append((2*(l+al-1)*x*P[-1]-(l+2*al-2)*P[-2])*fmpq(1,l))
    return P
def odd_p(m):
    q=3
    while q<=m:
        if m%q==0: return q
        q+=2
for n in range(3,31):
    N=n+2; p=odd_p(N)
    if p is None:
        if N==16: p=11
        else:
            m=N+2; p=5
            while m%p: p+=2
    P=geg(80,N); x=fmpq_poly([0,1]); q=P[p]//x
    bad=[l for l in range(1,81) if l!=p and (P[l].gcd(q)).degree()>0]
    print("n",n,"dimension",N,"p",p,"L0",p+1,"common zeros with degrees",bad)
