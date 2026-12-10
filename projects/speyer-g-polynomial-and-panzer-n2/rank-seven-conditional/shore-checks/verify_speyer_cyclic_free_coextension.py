from functools import lru_cache
from math import comb
from random import Random
from verify_speyer_ballot_divided_symmetrization import rank,cyc,components,bits,one
from explore_speyer_ballot_kernels import kernel

def restrict(R,I):
    return tuple(R[sum((int(s>>j&1))*p for j,p in enumerate(bits(I)))] for s in range(1<<I.bit_count()))
def contract(R,I):
    return tuple(r-R[I] for r in restrict(tuple(R[J|I] for J in range(len(R))),(len(R)-1)^I))
def dual(R):
    E=len(R)-1
    return tuple(I.bit_count()+R[E^I]-R[E] for I in range(len(R)))
def cofree(R):
    D=dual(R); return dual(D+tuple(min(D[-1],d+1) for d in D))
def polys(P,Q):
    R=[0]*(len(P)+len(Q)-1)
    for i,p in enumerate(P):
        for j,q in enumerate(Q):R[i+j]+=p*q
    return R
@lru_cache(None)
def g(R):
    if len(R)==1:return (1,)
    E=len(R)-1;n=E.bit_count();r=R[E]
    assert all(R[p]>0 and R[E^p]==r for p in bits(E)),R
    return tuple([0]+[(-1)**(len(components(E,R.__getitem__))-1)*one(r,n,cyc(E,R.__getitem__),i) for i in range(1,min(r,n-r)+1)])
def lminus(R):
    E=len(R)-1;b=len(components(E,R.__getitem__)) if E else 0
    G=g(R)
    return [(-1)**b*sum((-1)**i*comb(i,j)*G[i] for i in range(j,len(G))) for j in range(len(G))]
def ck(R):
    E=len(R)-1;r=R[-1];n=E.bit_count()
    if any(not R[p] or R[E^p]<r for p in bits(E)):return 0
    B=len(components(E,R.__getitem__))
    G=g(R)
    for p in bits(E):
        out=[0]*(n+1)
        for X in range(len(R)):
            if X&p or R[X|p]==R[X] or any(R[X^q]!=R[X] for q in bits(X)):continue
            R0=restrict(R,X)
            R1=contract(R,X|p)
            for i,h in enumerate(polys(lminus(R0),g(cofree(R1)))):
                out[i]+=(-1)**(B+1+X.bit_count()-R[X])*h
        assert tuple(out[:len(G)])==G and not any(out[len(G):]),(R,p,G,out)
    return n
if __name__=='__main__':
    rng=Random(620)
    tested=0
    for n in range(2,10):
        for r in range(1,n):tested+=ck(tuple(min(r,s.bit_count()) for s in range(1<<n)))
        for _ in range(15):
            r=rng.randrange(1,min(4,n-1)+1)
            V=rng.choices(range(1,1<<r),k=n)
            tested+=ck(tuple(rank([v for j,v in enumerate(V) if s>>j&1]) for s in range(1<<n)))
    print('cyclic subset convolution:',tested,'exact marked matroids')
