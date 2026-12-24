"""Finite audit of the empty-quotient polynomial in Section 3."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product


def partitions(n):
    if n == 0:
        yield ()
        return
    for pi in partitions(n-1):
        for i in range(max(pi,default=-1)+2):
            yield pi+(i,)


def falling(n,b):
    # (q)_b / q^n as a polynomial in 1/q
    coeff = [0]*(n-b)+[1]
    for i in range(1,b):
        coeff = coeff+[0]
        for j in range(len(coeff)-1,0,-1):
            coeff[j] -= i*coeff[j-1]
    return coeff


@lru_cache(None)
def recursive(H):
    if not H:
        return (1,)
    F = min(H)
    coeff = Counter()
    for chosen in product(*(F[:j]+(None,) for j in range(1,len(F)))):
        r = sum(v is not None for v in chosen)
        if r==0:
            continue
        root = {}
        for u,v in zip(F[1:],chosen):
            if v is not None:
                root[u]=root.get(v,v)
        contracted = frozenset(tuple(sorted({root.get(u,u) for u in e})) for e in H)
        reduced = frozenset(e for e in contracted if len(e)==len(F))
        for j,c in enumerate(recursive(reduced)):
            coeff[j+r] += (-1)**(r+1)*c
    return tuple(coeff[j] for j in range(max(coeff)+1))


for n,k in [(5,2),(5,3),(5,4),(5,5),(6,4)]:
    edges = list(combinations(range(n),k))
    data = []
    for pi in partitions(n):
        live = sum(1<<j for j,e in enumerate(edges) if len({pi[i] for i in e})==k)
        data.append((live,falling(n,max(pi)+1)))
    for mask in range(1,1<<len(edges)):
        H = frozenset(e for j,e in enumerate(edges) if mask>>j&1)
        coeff = recursive(H)
        expected = [0]*n
        for live,ff in data:
            if not (mask & live):
                for i,c in enumerate(ff):
                    expected[i]+=c
        assert list(coeff)+[0]*(n-len(coeff)) == expected
        assert coeff[0]==0 and all(abs(c)<=(2*k*k)**i for i,c in enumerate(coeff))
    print(n,k,(1<<len(edges))-1)
