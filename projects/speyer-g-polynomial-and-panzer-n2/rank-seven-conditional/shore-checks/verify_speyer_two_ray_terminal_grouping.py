from random import Random
from math import comb
from functools import lru_cache
from verify_speyer_positive_first_halfline_slice import two_sweeps,_greedy_sweep,basis,bits,rank
from search_speyer_cyclic_reserve_failure import cols
from verify_speyer_cyclic_free_coextension import contract,restrict,cyc,one

@lru_cache(None)
def afree(R):
    E=len(R)-1
    r=R[E]
    return one(r,E.bit_count()+1,cyc(E,R.__getitem__),r)

def delta(R,X,B):
    return R[X]+B.bit_count()-R[X|B]-(X&B).bit_count()

def check(R,z,H,flats):
    E=len(R)-1;h=R[H]
    if h<2:return 0
    N=restrict(R,H)
    flags=[F for F in flats if F&H==F and F!=H]
    A={F:afree(restrict(R,F))*afree(restrict(contract(R,F),sum((1<<j) for j,p in enumerate(bits(E^F)) if p&H))) for F in flags}
    T=[sum(w for F,w in A.items() if F&p) for p in bits(H)]
    assert len(set(T))==1,(R,H,A,T)
    T=T[0];B_H=sum(R[F]*w for F,w in A.items())-h*T
    I=basis(E,lambda X:R[X],z)
    DH=[drop for _,drop in _greedy_sweep(R,z,H)]
    d=R[H]-(I&H).bit_count()
    acc=sum(two_sweeps(R,z,F,H)*w for F,w in A.items() if w)
    memo={}
    for e in DH:
        high=sum(p for p in bits(I) if z[p.bit_length()-1]>z[e.bit_length()-1])
        for F,w in A.items():
            if w and R[F|high|e]==R[F|high]:
                memo[e]=memo.get(e,0)+w*delta(R,F,high|e)
    pred=d*B_H+comb(d+1,2)*T-sum(memo.values())
    assert pred==acc,(R,z,H,acc,pred)
    return 1
if __name__=='__main__':
    rng=Random(81);out=0
    for n in range(5,11):
        for _ in range(25):
            r=rng.randrange(2,min(6,n-1)+1)
            V=rng.sample(range(1,1<<r),n) if (1<<r)>n else rng.choices(range(1,1<<r),k=n)
            R=cols(V);E=len(R)-1
            L=[X for X in range(1,E) if all(R[X|q]>R[X] for q in bits(E^X))]
            z=rng.sample([11**a for a in range(n)],n)
            for H in rng.sample(L,min(25,len(L))):
                out+=check(R,z,H,L)
        print(n,out,flush=True)
