#!/usr/bin/env python3
from collections import Counter
from functools import lru_cache
from math import comb,prod

def gen(n):
    if not n:
        yield ();return
    for w in gen(n-1):
        for i in range(len(w)+1):yield w[:i]+(n,n)+w[i:]

def observed(w):
    B=[0]+[i for i in range(1,len(w)) if w[i-1]>w[i]]+[len(w)]
    if any(w[i]>w[j] for i,j in zip(B,B[1:-1])):return None
    return tuple(j-i for i,j in zip(B,B[1:]))

def recurrence(n,a):
    @lru_cache(None)
    def f(N,j,t):
        if j>=len(a) or t>a[j]:return 0
        if not N:return int(j==len(a)-1 and t==a[j])
        S=0
        for p in range(1 if N==n else N):
            for i in range(N-p):
                u=t+2*p;v=j
                if p:
                    if u!=a[v]:continue
                    u=0;v+=1
                u+=1+2*i
                if i:
                    if v>=len(a) or u!=a[v]:continue
                    u=0;v+=1
                S+=comb(N-1,p+i)*comb(p+i,p)*f(N-1-p-i,v,u+1)
        return S
    return f(n,0,0)

def formula(L):
    n=sum(L); P=1
    for a in L[:-1]:
        P*=comb(n-1,a-1)-1
        n-=a
    return P

if __name__=='__main__':
    tests=words=0
    for n in range(1,9):
        D=Counter()
        for w in gen(n):
            words+=1
            r=observed(w)
            if r:D[r]+=1
        # Compare all even compositions, every equal composition, and every observed composition.
        even={tuple(2*(y-x) for x,y in zip(I,I[1:]))
              for mask in range(1<<(n-1))
              for I in [(0,)+tuple(j for j in range(1,n) if mask>>(j-1)&1)+(n,)]}
        checks=set(D)|even|{(2*n//d,)*d for d in range(1,2*n+1) if 2*n%d==0}
        for a in sorted(checks):
            assert recurrence(n,a)==D[a],(n,a,D[a])
            if not any(x%2 for x in a):assert formula([x//2 for x in a])==D[a]
            tests+=1
    print(words,'literal Stirling words and',tests,'run-composition identities passed')
