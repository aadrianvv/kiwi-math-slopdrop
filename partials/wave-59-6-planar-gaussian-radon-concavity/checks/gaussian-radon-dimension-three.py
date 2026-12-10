"""Exact certificates: polynomial positivity and rigorous Gaussian integrals."""
from fractions import Fraction as F
from functools import lru_cache
from math import comb
import sympy as s
def polynomial():
    k,m=s.symbols('k m')
    l=k+m
    n=k+l
    N=n+1
    A=(l+1)*(k-1)+(k+1)**2*(k+2)/l-2*k*(k+1)
    C=N*((l+1)*(m+2)/k+(k+1)*(m-2)/l-2*m)
    D=N*N*(4*k+m*m+4)/(l*(l+1))
    b=1+sum(s.prod((x-j)/(y+j+1) for j in range(i)) for x,y in [(k,l),(l,k)] for i in [1,2,3])
    S=N/(l+1)*sum(s.prod((k-j)/(l+2+j) for j in range(i)) for i in [1,2,3])
    numer,denom=s.fraction(s.factor(2*A*b+C*S-D))
    factor=(k+1)*(k+2)*(k+3)*s.prod(k+m+i for i in range(5))
    assert s.expand(denom-factor)==0
    P=s.Poly(numer.subs(k,k+3),k,m)
    Q=s.Poly(numer.subs(k,2).subs(m,m+2),m)
    assert all(c>=0 for c in P.coeffs()+Q.coeffs())
    print('Positive benchmark expansions:',len(P.terms()),len(Q.terms()),'terms.',flush=True)
def pi_interval():
    def atan(x,N):
        F0=sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(N))
        F1=F0+(-1)**N*x**(2*N+1)/(2*N+1)
        return min(F0,F1),max(F0,F1)
    a,b=atan(F(1,5),28);c,d=atan(F(1,239),11)
    return 16*a-4*d,16*b-4*c
C0,C1=F(3989422804014326,10**16),F(3989422804014328,10**16)
pl,ph=pi_interval()
assert C0*C0*2*ph<1<C1*C1*2*pl
S0,S1=F(17320508075688772,10**16),F(17320508075688774,10**16)
assert S0*S0<3<S1*S1
@lru_cache(None)
def cdf(x):
    if x<0:
        a,b=cdf(-x)
        return 1-b,1-a
    term=x
    summ=F(0)
    for j in range(128):
        summ+=term
        term=-term*x*x*(2*j+1)/(2*(j+1)*(2*j+3))
    assert term>=0
    lo=max(F(0),summ)
    hi=summ+term
    return F(1,2)+C0*lo,F(1,2)+C1*hi
def intervals():
    # Coarsen the exact rational enclosures to fixed lattice endpoints.
    # This avoids huge denominators in the integral estimates.
    scale=10**14
    def down(x):return F(x.numerator*scale//x.denominator,scale)
    def up(x):return -down(-x)
    mesh=128
    grid=[F(i,mesh) for i in range(-6*mesh,6*mesh+1)]
    c0=[tuple(f(v) for f,v in zip((down,up),cdf(x))) for x in grid]
    cp=[]
    for x in grid:
        a,b=sorted((x/S0,x/S1))
        cp.append((down(cdf(a)[0]),up(cdf(b)[1])))
    masses=[(max(F(0),y[0]-x[1]),y[1]-x[0]) for x,y in zip(c0,c0[1:])]
    tail=c0[0][1]+1-c0[-1][0]
    def moment(a,b):
        dl=F(0);dh=tail
        for (u,_),(_,v),(ml,mh) in zip(cp,cp[1:],masses):
            dl+=ml*u**a*(1-v)**b
            dh+=mh*v**a*(1-u)**b
        return dl,dh
    moments={(k,l):moment(k,l) for k in range(9) for l in range(9-k)}
    for n in range(7,12):
        def p(k):
            l=n-k
            value=[F(2,comb(n,k))]*2
            for a,b,c in [(k-1,l-2,F(k*l*(l-1),6)),(k-2,l-1,F(k*l*(k-1),6))]:
                if c:
                    for side in range(2):value[side]+=c*moments[a,b][side]
            return value
        diff=p(1)[0]+p(3)[0]-2*p(2)[1]
        assert diff>0,(n,diff)
        print(n,'certified lower bound on edge second difference',float(down(diff)),flush=True)
if __name__=='__main__':
    polynomial()
    intervals()
