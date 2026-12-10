"""Brute-force the Grundy degree criterion and paid/free algorithm on all graphs through 6."""
from itertools import combinations
from functools import lru_cache

def brute(N):
    n=len(N); full=(1<<n)-1
    @lru_cache(None)
    def f(U):
        if U==full:return 0
        return 1+max(f(U|row) for row in N if row&~U)
    return f(0)

def closure(N,U):
    while True:
        old=U
        for row in N:
            D=row&~U
            if D and not D&(D-1): U|=D
        if U==old:return U

def bound_test(N,s):
    full=(1<<len(N))-1
    delta=min(map(int.bit_count,N))
    @lru_cache(None)
    def search(U,b):
        U=closure(N,U)
        if U==full:return True
        return any(search(U|r,b-(r&~U).bit_count()+1)
                   for r in N if 2<=(r&~U).bit_count()<=b+1)
    return any(search(row,s+delta-row.bit_count())
               for row in N if row.bit_count()<=delta+s)

ct=0
for n in range(2,7):
    edges=list(combinations(range(n),2))
    for mask in range(1<<len(edges)):
        N=[0]*n
        for i,(v,w) in enumerate(edges):
            if mask>>i&1:
                N[v]|=1<<w
                N[w]|=1<<v
        if not all(N):continue
        L=brute(N)
        delta=min(map(int.bit_count,N))
        assert all(bound_test(N,s)==(L>=n-delta+1-s) for s in range(3)),(N,L,delta)
        ct+=1
print(ct,'labeled isolate-free graphs, exact optima vs criteria at slack 0,1,2')
