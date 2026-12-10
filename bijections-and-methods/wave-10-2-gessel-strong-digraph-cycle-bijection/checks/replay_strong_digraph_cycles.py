"""Brute SCC counts, and independent labeled weighted cycle counts."""
from itertools import combinations
from functools import lru_cache

def strong(rows):
    n=len(rows)
    def reach(adj):
        seen=todo=1
        while todo:
            b=todo&-todo; todo^=b
            v=b.bit_length()-1
            q=adj[v]&~seen
            todo|=q;seen|=q
        return seen==(1<<n)-1
    rev=[sum(((row>>v)&1)<<i for i,row in enumerate(rows)) for v in range(n)]
    return reach(rows) and reach(rev)

def count(n,tournament=False):
    es=list(combinations(range(n),2)) if tournament else [(u,v) for u in range(n) for v in range(n) if u!=v]
    A=[0]*n
    if tournament:
        for i,j in es: A[j]|=1<<i
    res=strong(A)
    for i in range(1,1<<len(es)):
        j=((i&-i).bit_length()-1)
        u,v=es[j]; A[u]^=1<<v
        if tournament: A[v]^=1<<u
        res+=strong(A)
    return res

t=[0]+[count(n,True)*2**(n*(n-1)//2) for n in range(1,6)]
@lru_cache(None)
def seq(labels):
    if labels==0: return 1
    sub=labels; out=0
    while sub:
        out+=t[sub.bit_count()]*seq(labels^sub)
        sub=(sub-1)&labels
    return out
for n in range(1,6):
    labels=(1<<n)-1
    sub=labels;rhs=0
    while sub:
        if sub&1: rhs+=t[sub.bit_count()]*seq(labels^sub)
        sub=(sub-1)&labels
    lhs=count(n)
    assert lhs==rhs,(n,lhs,rhs)
    print(n,lhs,rhs,flush=True)
