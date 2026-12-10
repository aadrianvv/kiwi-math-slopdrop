from itertools import product
from math import gcd

def mat(p,k,strict):
    j=len(p); a=[[0]*j for _ in range(j)]
    for s in range(j):
        active=[0]+[i for i in range(1,s+1) if p[:i]==p[s-i:s]]
        for x in range(k):
            if any(x<p[i] for i in active): continue
            if strict and j-1 in active and x==p[-1]: continue
            t=max([0]+[i+1 for i in active if i+1<j and x==p[i]])
            a[s][t]+=1
    return a

def mul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]

def count(n,k,j):
    total=0
    ds={gcd(r,n):0 for r in range(n)}
    for r in range(n): ds[gcd(r,n)]+=1
    for prefix in product(range(k),repeat=j-1):
        for strict in (False,True):
            a=mat(prefix+(k-1,),k,strict)
            b=[[int(r==c) for c in range(j)] for r in range(j)]
            for d in range(1,n+1):
                b=mul(b,a)
                if d in ds: total+=(-1 if strict else 1)*ds[d]*sum(b[i][i] for i in range(j))
    assert total%n==0
    return total//n

rows=words=0
for k,lim in [(1,9),(2,9),(3,7),(4,5)]:
    for n in range(1,lim+1):
        counts=[0]*n
        for w in product(range(k),repeat=n):
            words+=1
            if w==min(w[i:]+w[:i] for i in range(n)):
                for j,a in enumerate(w): counts[j]+=a==k-1
        for j,c in enumerate(counts,1):
            assert c==count(n,k,j),(n,k,j,c,count(n,k,j))
            rows+=1
print(rows,'exact position counts across',words,'indexed words')
