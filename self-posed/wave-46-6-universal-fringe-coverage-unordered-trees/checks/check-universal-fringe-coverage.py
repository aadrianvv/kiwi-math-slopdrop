from itertools import combinations
from functools import lru_cache
import mpmath as mp

def coeffs(N,k=0,t=0):
    a=[0]*(N+1)
    ex=[1]+[0]*N
    sig=[0]*(N+1)
    for n in range(1,N+1):
        H=sig[n]+sum(sig[j]*ex[n-j] for j in range(1,n))
        assert H%n==0
        b=H//n
        a[n]=int(n==1)+b-t*int(n==k)
        ex[n]=b+a[n]
        for j in range(n,N+1,n):
            sig[j]+=n*a[n]
    return a

@lru_cache(None)
def leaves(T):
    return sum(map(leaves,T)) if T else 1

@lru_cache(None)
def fringe(T):
    return frozenset({T}).union(*(fringe(x) for x in T))

by=[[],[()]]
for n in range(2,11):
    available=[t for group in by for t in group]
    def families(start,rem,parts):
        if not rem:
            if len(parts)>=2:yield tuple(parts)
            return
        for j in range(start,len(available)):
            x=available[j];m=leaves(x)
            if m>rem:break
            yield from families(j,rem-m,[*parts,x])
    by.append(list(families(0,n,[])))
assert [len(x) for x in by]==coeffs(10)
tab=0
for k in range(2,6):
    for t in (1,2):
        a=coeffs(10,k,t)
        for banned in combinations(by[k],t):
            for n in range(1,11):
                assert a[n]==sum(not bool(set(banned)&fringe(T)) for T in by[n])
                tab+=1
print(tab,'exact equal-size avoidance tests; base counts',coeffs(10)[1:])

mp.mp.dps=35
main=coeffs(65)
def hf(a,z):
    return sum(mp.polyval(a[:0:-1],z**j)*(z**j)/j for j in range(2,55))
G=lambda z:z+1+2*hf(main,z)-2*mp.log(2)
rho=mp.findroot(G,(mp.mpf('.25'),mp.mpf('.38')))
alpha=1/(rho*mp.diff(G,rho))
print('rho =',mp.nstr(rho,16),'alpha =',mp.nstr(alpha,16))
for k in (3,5,8,12,16,20,24):
    for t in (1,2):
        a=coeffs(65,k,t)
        fun=lambda z:z+1-t*z**k+2*hf(a,z)-2*mp.log(2)
        R=mp.findroot(fun,(rho, rho+ t*rho**k))
        ratio=mp.log(R/rho)/(t*alpha*rho**k)
        print(k,t,mp.nstr(ratio,12))
