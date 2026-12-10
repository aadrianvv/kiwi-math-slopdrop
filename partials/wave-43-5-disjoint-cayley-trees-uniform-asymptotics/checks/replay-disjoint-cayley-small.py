"""Exact Cayley enumeration and independent matrix-tree avoidance checks."""
from itertools import product,combinations
from heapq import heapify,heappop,heappush
from collections import Counter

def trees(n):
    index={x:i for i,x in enumerate(combinations(range(n),2))}
    out=[]
    for pr in product(range(n),repeat=n-2):
        d=[1+pr.count(i) for i in range(n)]
        leaves=[i for i in range(n) if d[i]==1]
        heapify(leaves)
        mask=0
        for i in pr:
            j=heappop(leaves)
            mask|=1<<index[tuple(sorted((i,j)))]
            d[i]-=1
            if d[i]==1: heappush(leaves,i)
        mask|=1<<index[tuple(sorted(leaves))]
        out.append(mask)
    assert len(set(out))==n**(n-2)
    return list(index),out

def det(M):
    M=[a[:] for a in M]
    old=1
    n=len(M)
    for k in range(n-1):
        p=M[k][k] # symmetric positive semidefinite; a zero pivot means singular
        if not p:return 0
        for i in range(k+1,n):
            for j in range(k+1,n):
                z=M[i][j]*p-M[i][k]*M[k][j]
                assert z%old==0
                M[i][j]=z//old
        old=p
    return M[-1][-1]

def tau_from_available(n,E,available):
    M=[[0]*n for _ in range(n)]
    for i,(u,v) in enumerate(E):
        if (available>>i)&1:
            M[u][u]+=1;M[v][v]+=1
            M[u][v]-=1;M[v][u]-=1
    return det([r[:-1] for r in M[:-1]])

for n in range(3,8):
    E,ts=trees(n)
    full=(1<<len(E))-1
    ans=0
    by_type=Counter()
    for i,t in enumerate(ts):
        f=tau_from_available(n,E,full^t)
        if i<128: assert f==sum(t&s==0 for s in ts)
        ans+=f
        by_type[f]+=1
    assert ans<=len(ts)**2
    print(n,ans,"ordered pairs",len(by_type),"avoidance counts")
    if n==6:
        ss=set(ts)
        direct=0
        for t in ts:
            for s in ts:
                if not(t&s):
                    direct+=(full^(t|s)) in ss
        assert direct>0
        print(n,direct,"ordered triples by direct replay")

# Classical common-forest inclusion-exclusion for two trees:
# integer-scaled coefficients of the exponential formula for forests.
from math import comb,log
for n in [4,5,6,7,32,64,128,256]:
    G=[1]
    coeff=[0]+[(-1)**(s-1)*s**s*n*n for s in range(1,n+1)]
    for m in range(1,n+1):
        G.append(sum(comb(m-1,s-1)*coeff[s]*G[m-s] for s in range(1,m+1)))
    got,rem=divmod(G[n],n**4)
    assert rem==0
    if n<=7: assert got=={4:12,5:1140,6:147240,7:27351240}[n]
    else: print(n,"scaled first correction",round(n*(log(got/n**(2*n-4))+2),6))
