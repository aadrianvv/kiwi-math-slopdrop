"""Check the exact chain counts by exhaustive enumeration through length 19."""
from collections import Counter
from functools import lru_cache

@lru_cache(None)
def borders(n):
    if n==0:
        return {()}
    return {tuple(b for b in range(n) if (x >> (n-b)) == (x & ((1<<b)-1)))
            for x in range(1 << (n-1))}

def term(n,j,k):
    A = 2**(k+1)*j - j+1
    V = [0]*(n+1)
    for t in range(n//A+1):
        V[t*A] = len(borders(t))
    for i in range(k+1):
        w = j << i
        for a in range(w,n+1):
            V[a] += V[a-w]
        V = [0]*min(w,n+1) + V[:max(0,n+1-w)]
    return V[n]

for n in range(1,20):
    C=Counter()
    for B in borders(n):
        p = n-max(B)
        j,r = divmod(n,p)
        if j<2:
            continue
        s=max(t for t in B if t<p)
        h=p+r-s
        assert r in B and r<=s
        if h<=s:
            assert s-h in B
            continue
        t,k=s,0
        while t>r:
            u=max(b for b in B if b<t)
            if 2*u>=t:
                break
            t,k=u,k+1
        if t==r:
            C[j,k]+=1
    actual = {(j,k):term(n,j,k) for j in range(2,n+1) for k in range(n.bit_length())}
    assert all(actual[key]==C[key] for key in actual) and C.keys()<=actual.keys()
print("All chain counts agree for n=1,...,19")
