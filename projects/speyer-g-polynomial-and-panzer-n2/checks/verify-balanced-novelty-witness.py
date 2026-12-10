"""Exact balanced binary witness outside three previously checked positivity routes."""
from itertools import product
from functools import lru_cache

S = (1,2,4,8,15,17,18,36,40,49,64,80,96,112)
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
def r_dual(X): return X.bit_count()-7+rank(ALL^X)
def isflat(X,r=rank): return all(r(X|m)>r(X) for m in (1<<i for i in range(len(S))) if not X&m)
def connected(E,r): return all(r(E)>0 and r(X)+r(E^X)>r(E) for X in submasks(E) if 0<X<E)
def cconnected(X,r=rank): return connected(ALL^X,lambda Z:r(Z|X)-r(X))
C=mask((1,2,17,18)); D=mask((4,8,36,40))
F=mask((1,2,4,17,18,36,49))
assert rank(ALL)==7 and connected(ALL,rank)
assert rank(F)==5 and isflat(F) and not cconnected(F)
assert rank(C)==rank(D)==3 and rank(C|D)==6
assert isflat(ALL^(C|D),r_dual) and not cconnected(ALL^(C|D),r_dual)
assert isflat(C) and isflat(D) and cconnected(C) and cconnected(D)
assert connected(C,rank) and connected(D,rank)
Z=mask((1,2,4,8))
assert rank(Z)==4 and set(x&112 for x in S)-{0}=={16,32,48,64,80,96,112}
bases=[X for X in submasks(ALL) if X.bit_count()==7 and rank(X)==7]
pair=next((X for X in bases if rank(ALL^X)==7),None)
dense=[X for X in submasks(ALL) if X.bit_count()>2*rank(X)]
print('Witness:',S)
print('Two complementary bases:',pair is not None, 'has proper crowded set:',bool(dense))
print('Checked: disconnected flat contractions in both orientations; incompatible split flacets; Fano minor.')
