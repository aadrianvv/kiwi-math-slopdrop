from math import comb
from fractions import Fraction
import mpmath as mp
mp.mp.dps=35
zeta=mp.zeta
def summ(n,m):
    r=[mp.mpf(0) for _ in range(4)]
    for k in range(1,n):
        b=n%k
        f=mp.mpf(b)/k
        d=mp.mpf(min(b,k-b))/k
        v=(mp.mpf(n)/(n-k))**m
        t=(-1)**(k-1)
        for i,x in enumerate((f,d,t*f,t*d)): r[i]+=x*v
    return r
def c(m,nearest=False):
    if not nearest:
        return sum(Fraction(1,i) for i in range(1,m-1))-1+sum(
            mp.mpf(comb(m-1,s))*zeta(s)/(m-1) for s in range(2,m))
    def D(r):
        return 2*mp.log(2) if r==1 else (2**r-2)*zeta(r)
    return sum(mp.mpf(1)/i for i in range(1,m-1))-1-mp.euler+mp.log(mp.pi)+sum(
        2*comb(m-2,s-1)*D(s-1)/(s*(s-1)) for s in range(2,m))
def mains(n,m):
    if m<2:
        return [n*(1-mp.euler if m==0 else 1),
                n*(mp.log(4/mp.pi) if m==0 else mp.log(2)),0,0]
    A=sum(zeta(s)*n**s for s in range(2,m))+n*mp.log(n)
    J=(-1)**n*sum(mp.altzeta(s)*n**s for s in range(1,m))
    return [A-c(m)*n,A-c(m,True)*n,J,J]
for n in (1000,1001,5000,5001,20000,20001):
    for m in range(7):
        values=summ(n,m)
        main=mains(n,m)
        err=[float((x-y)/n) for x,y in zip(values,main)]
        assert all(abs(e)<.08 for e in err),(n,m,err)
        if m>=2:
            assert (-1)**n*values[2]>0 and (-1)**n*values[3]>0
        if n>19999:print(n,m,*(round(e,7) for e in err))
print('All 168 numerical asymptotic and parity comparisons passed')
