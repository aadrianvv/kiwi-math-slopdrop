"""Exact ranks and old-criterion exclusions for a rank-six balanced binary matroid."""
from itertools import combinations
from functools import lru_cache

S=(4,8,14,16,18,36,40,48,64,80,96,112)
ALL=(1<<len(S))-1
def mask(v): return sum(1<<S.index(x) for x in v)
def submasks(x):
    y=x
    while True:
        yield y
        if not y: break
        y=(y-1)&x
@lru_cache(None)
def rank(X):
    b=[0]*7
    for i,x in enumerate(S):
        if not (X>>i)&1: continue
        while x:
            t=x.bit_length()-1
            if not b[t]:
                b[t]=x;break
            x^=b[t]
    return sum(bool(x) for x in b)
def r_dual(X): return X.bit_count()-6+rank(ALL^X)
def isflat(X,r=rank): return all(r(X|m)>r(X) for m in (1<<i for i in range(len(S))) if not X&m)
def connected(E,r): return all(r(X)+r(E^X)>r(E) for X in submasks(E) if 0<X<E)
def cconnected(X,r=rank): return connected(ALL^X,lambda Z:r(Z|X)-r(X))
F=mask((16,36,40,96,112)); G=mask((14,18,48,96,112))
C=mask((8,40,80,112)); D=mask((4,36,80,112))
assert rank(ALL)==6 and connected(ALL,rank)
assert isflat(F) and not cconnected(F) and isflat(G,r_dual) and not cconnected(G,r_dual)
assert rank(C)==rank(D)==3 and (C|D).bit_count()==6
assert all(isflat(X) and connected(X,rank) and cconnected(X) for X in (C,D))
Z=(4,8,14)
W={0}
for x in Z: W|={x^y for y in W}
assert len(W)==8 and len({min(x^y for y in W) for x in S}-{0})==7
print('FSS outside both orientations; incompatible split flacets; Fano minor.')
