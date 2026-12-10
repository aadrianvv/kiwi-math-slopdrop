#!/usr/bin/env python3
from itertools import combinations, permutations, product
from math import comb, factorial
from collections import Counter
import sys

def mul(P,Q,cap):
    Z=Counter()
    for a,c in P.items():
        for b,d in Q.items():
            z=tuple(x+y for x,y in zip(a,b))
            if all(x<=y for x,y in zip(z,cap)):Z[z]+=c*d
    return Z

def mon(S,q):
    return tuple(int(i in S) for i in range(q))

def tau_sum(q,d,e,t):
    R=tuple(i for i in range(q) if i!=t)
    P = {}
    for i in R:
        inc={}
        for j in R+(t,):
            if j!=i:
                inc[j] = Counter({mon(S,q):1 for S in combinations(range(q),d[i]) if j in S})
        for j in R:
            if j==i:
                P[i,j]=sum(inc.values(),Counter())
            else:
                P[i,j]={v:-a for v,a in inc[j].items()}
    top=Counter({mon(S,q):1 for S in combinations(range(q),d[t])})
    ans=0
    for J in permutations(R):
        pp=top
        for i,j in zip(R,J):pp=mul(pp,P[i,j],e)
        ans+=(-1)**sum(a>b for a,b in combinations(J,2))*pp[e]
    return ans

def all_active(q):
    ans=0;t=q-1
    for d in product(*(list(range(1,q+1)) if i!=t else list(range(q+1)) for i in range(q))):
        F=factorial(d[t])
        for i in range(q-1):F*=factorial(d[i]-1)
        if d[t]:
            ans+=q*F*tau_sum(q,d,d,t)
        if q>=2 and d[t]<q:
            e=list(d);e[0]-=1;e[t]+=1
            ans+=q*(q-1)*F*tau_sum(q,d,tuple(e),t)
    return ans

def brute(n):
    def extend(v,used):
        return 1+sum(extend(u,used|(1<<(v*n+u))) for u in range(n) if not used>>(v*n+u)&1)
    return 1+sum(extend(v,0) for v in range(n))

known=(3,25,1885,3636297,327094648711)
limit=int(sys.argv[1]) if len(sys.argv)>1 else 3
z=[all_active(i) for i in range(1,limit+1)]
for n in range(1,limit+1):
    v=1+n+sum(comb(n,q)*z[q-1] for q in range(1,n+1))
    assert v==known[n-1]
    if n<=3:assert v==brute(n)
    print(n,v,flush=True)
