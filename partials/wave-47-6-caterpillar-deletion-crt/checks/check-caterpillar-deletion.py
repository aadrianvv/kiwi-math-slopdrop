"""Finite check of the induced-subset/path identity; evaluate series scales."""
from itertools import combinations
from math import sqrt, exp
from functools import cache

@cache
def rooted(n):
    if n==1:return ((),)
    L=sorted((T,k) for k in range(1,n) for T in rooted(k))
    def fill(k,j):
        if k==0:yield ()
        for h in range(j,len(L)):
            T,m=L[h]
            if m<=k:
                for Q in fill(k-m,h):yield (T,)+Q
    return tuple(fill(n-1,0))

def graph(T):
    A=[]
    def visit(P,p):
        v=len(A);A.append(set())
        if p>=0:A[v].add(p);A[p].add(v)
        for Q in P:visit(Q,v)
    visit(T,-1)
    return A

def code(G,v,p):
    return tuple(sorted(code(G,u,v) for u in G[v] if u!=p))

def exact(G):
    n=len(G)
    for k in range(n,0,-1):
        for S in combinations(range(n),k):
            S=set(S); r=min(S); C={r}; Q=[r]
            for v in Q:
                for u in (G[v]&S)-C:C.add(u);Q.append(u)
            if C!=S:continue
            U={v for v in S if len(G[v]&S)>1}
            if all(len(G[v]&U)<=2 for v in U):return k

def paths(G):
    def dfs(v,p,s):
        s+=len(G[v])-1
        return max([s]+[dfs(u,v,s) for u in G[v] if u!=p])
    return 2+max(dfs(v,-1,0) for v in range(len(G)))

count=0
for n,known in enumerate([1,1,1,2,3,6,11,23,47,106],1):
    seen=set()
    for T in rooted(n):
        G=graph(T); Q=min(code(G,v,-1) for v in range(n))
        if Q in seen:continue
        seen.add(Q)
        assert exact(G)==paths(G)
        count+=1
    assert len(seen)==known
print(count,'unlabelled free trees: exhaustive subset optimum agrees with weighted path maximum.')

N=90
a=[0,1]
for n in range(2,N+1):
    S=sum(a[n-k]*sum(d*a[d] for d in range(1,k+1) if k%d==0) for k in range(1,n))
    q,r=divmod(S,n-1)
    assert r==0
    a.append(q)
assert a[1:11]==[1,1,2,4,9,20,48,115,286,719]
def D(x):
    return sum(c*x**n for n,c in enumerate(a))
def xDp(x):
    return sum(n*c*x**n for n,c in enumerate(a))
l,r=.33,.34
for _ in range(40):
    m=(l+r)/2
    if m*exp(1+sum(D(m**j)/j for j in range(2,40)))<1:l=m
    else:r=m
rho=(l+r)/2
b=2+sum(D(rho**j) for j in range(2,40))
mu=1+sum(xDp(rho**j) for j in range(2,40))
print(f'rho={rho:.12f}, b={b:.12f}, mu={mu:.12f}, CRT scale={2*b/sqrt(mu):.12f}')
