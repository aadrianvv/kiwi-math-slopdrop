"""Exact polynomial DP for independent identical degree draws."""
from collections import defaultdict, Counter
from itertools import combinations_with_replacement
from math import comb, factorial, prod

def weighted(n, w):
    # w[d] counts faces of degree d, or is a nonnegative rational weight.
    w = (list(w) + [0]*n)[:n]
    wp = [[c**e for e in range(n+1)] for c in w]
    ans = wp[0][n]
    for h in range(1,n): # Durfee index; d_(h)>=h and d_(h+1)<=h
        if not any(w[h:]): continue
        prev = {(n-h+1, 0, b, 0):comb(n,n-h-b)*wp[0][n-h-b]
                for b in range(n-h+1) if b == n-h or w[0]}
        for i in range(1,h+1):
            nxt = defaultdict(int)
            for (v,r,b,s), coeff in prev.items():
                usable = h+b-i+1+r
                for a in range(min(v,n-h,b+s),0,-1):
                    if not w[h-1+a]: continue
                    close = r if v!=a else 0
                    fact = coeff
                    if close:
                        fact *= comb(usable,close)*wp[h-1+v][close]
                    nr = r+1 if v==a else 1
                    ns = s+b-a
                    if i==h:
                        if ns%2==0:
                            if a==1: ans += fact*wp[h][b+nr]
                            else: ans += fact*comb(b+nr,nr)*wp[h-1+a][nr]*wp[h][b]
                        continue
                    q = usable-close
                    for nb in (range(b+1) if w[i] else [b]):
                        j = b-nb
                        nxt[a,nr,nb,ns] += fact*comb(q,j)*wp[i][j]
            prev = nxt
    return ans

def brute(n,w):
    f=[d for d in range(min(n,len(w))) if w[d]]
    ans=0
    for tup in combinations_with_replacement(f,n):
        z=tup[::-1]
        if sum(z)%2 or any(sum(z[:i])>i*(i-1)+sum(min(i,x) for x in z[i:])
                            for i in range(1,n+1)):continue
        counts=Counter(z)
        ans += factorial(n)//prod(factorial(k) for k in counts.values())*prod(w[x]**k for x,k in counts.items())
    return ans

if __name__=='__main__':
    from random import Random
    rng=Random(518376)
    checks=0
    for n in range(1,11):
        laws=[[0]+[1]*k for k in range(1,8)]+[[1]*n]+[[rng.randrange(4) for d in range(n)] for _ in range(10)]
        for w in laws:
            assert weighted(n,w)==brute(n,w),(n,w,weighted(n,w),brute(n,w))
            checks+=1
    vals=[weighted(n,[0]+[1]*6) for n in range(2,17)]
    assert vals[:13]==[1,4,31,327,4421,72789,682070,4803198,30008463,181262139,1088339919,6530336140,39182081047]
    assert vals[-2:]==[6**15//2,6**16//2]
    print(checks,'exact histogram-law comparisons; all known D6 counts matched')
    import sys
    for n in ((10,12,16,20,24,28) if "--extended" in sys.argv else (10,12,16)):
        print(n,weighted(n,[1]*n))
