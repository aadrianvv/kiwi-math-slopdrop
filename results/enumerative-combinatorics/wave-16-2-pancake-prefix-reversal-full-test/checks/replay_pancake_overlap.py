from itertools import combinations
from math import factorial
from collections import deque
from sympy.combinatorics import Permutation, PermutationGroup

def compose(f,g):
    return tuple(f[g[i]] for i in range(len(f)))

def prefix(n,j):
    return tuple(j-1-i if i<j else i for i in range(n))

def interval(n,j,s):
    return tuple(2*s+j-1-i if s<=i<s+j else i for i in range(n))

def detect(n,m,k,rs):
    a=n-m
    starts=set(range(0,n-k+1,a))|set(range(n-k,-1,-a))
    for u in sorted(starts):
        v=u+k-1
        if v not in starts:
            continue
        def rep(s):
            rot=compose(rs[n],rs[m])
            inv=compose(rs[m],rs[n])
            q=tuple(range(n))
            if s%a==0:
                for _ in range(s//a):
                    q=compose(rot,q)
            else:
                q=rs[n]
                for _ in range((n-k-s)//a):
                    q=compose(inv,q)
            return tuple(q[rs[k][q.index(i)]] for i in range(n))
        f,g=rep(u),rep(v)
        assert f==interval(n,k,u) and g==interval(n,k,v)
        c=compose(compose(f,g),compose(f,g))
        assert {i for i in range(n) if c[i]!=i}=={u,v,v+k-1}
        return (u,v,v+k-1)

def connected(n,seed,gens):
    seen={seed}; q=deque([seed]); adj=[set() for _ in range(n)]
    while q:
        s=q.popleft()
        for u,v in combinations(s,2):
            adj[u].add(v);adj[v].add(u)
        for g in gens:
            t=tuple(sorted(g[x] for x in s))
            if t not in seen:
                seen.add(t);q.append(t)
    seen={seed[0]};q=deque(seen)
    while q:
        for i in adj[q.popleft()]-seen:
            seen.add(i);q.append(i)
    return len(seen)==n

def forest_connected(n,seed,gens):
    parent=list(range(n)); size=[1]*n; work=deque()
    def root(x):
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    def merge(u,v):
        a,b=root(u),root(v)
        if a==b: return
        if size[a]<size[b]: a,b=b,a
        parent[b]=a; size[a]+=size[b]; work.append((u,v))
    merge(*seed[:2])
    while work:
        u,v=work.popleft()
        for g in gens: merge(g[u],g[v])
    return size[root(0)]==n

coverage=interior=expected=0
for n in range(4,27):
    rs={j:prefix(n,j) for j in range(2,n+1)}
    for k,m in combinations(range(2,n),2):
        seed=detect(n,m,k,rs)
        if seed is None: continue
        cov=connected(n,seed,(rs[n],rs[m],rs[k]))
        assert cov==forest_connected(n,seed,(rs[n],rs[m],rs[k]))
        odd=any(j%4>=2 for j in (k,m,n))
        pred=cov and odd
        G=PermutationGroup(*[Permutation(list(rs[j])) for j in [n,m,k]])
        assert pred==(G.order()==factorial(n))
        coverage+=1;interior+=int(k>=4 and m<=n-3)
        expected+=int(pred)
print(f'{coverage} overlap triples; {interior} interior triples; {expected} generate the symmetric group')
from math import gcd
diagonals=0
for n in range(6,43):
    for a in range(2,(n-2)//2+1):
        m,k=n-a,a+1
        rs={j:prefix(n,j) for j in (n,m,k)}
        seed=detect(n,m,k,rs)
        assert seed is not None
        pred=gcd(a,n-1)==1 and any(j%4>=2 for j in (k,m,n))
        assert pred==(connected(n,seed,tuple(rs.values())) and any(j%4>=2 for j in (k,m,n)))
        assert connected(n,seed,tuple(rs.values()))==forest_connected(n,seed,tuple(rs.values()))
        G=PermutationGroup(*[Permutation(list(rs[j])) for j in (n,m,k)])
        assert pred==(G.order()==factorial(n))
        diagonals+=1
print(f'{diagonals} diagonal instances independently confirmed by group order')

trans=0
for n in range(4,51):
    rs={j:prefix(n,j) for j in range(2,n+1)}
    for k,m in combinations(range(2,n),2):
        a=n-m
        if k<a: continue
        d=gcd(a,n-k)
        actual=0
        unseen=set(range(n))
        while unseen:
            q=deque([unseen.pop()]); actual+=1
            while q:
                s=q.popleft()
                for r in (rs[k],rs[m],rs[n]):
                    if r[s] in unseen:
                        unseen.remove(r[s]);q.append(r[s])
        pred=(d+sum((2*j-n+1)%d==0 for j in range(d)))//2
        assert pred==actual
        trans+=1
print(f'{trans} orbit counts independently confirmed by direct position traversal')
