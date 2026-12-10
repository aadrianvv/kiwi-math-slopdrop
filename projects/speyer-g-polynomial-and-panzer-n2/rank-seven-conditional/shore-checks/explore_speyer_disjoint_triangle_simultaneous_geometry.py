#!/usr/bin/env python3
"""Exact two-flag test of simultaneous low cocircuit promotions, rank seven n=14."""
from itertools import combinations
from functools import lru_cache
import random
from explore_speyer_single_triangle_rank7_shores import xor,span
from explore_speyer_two_triangles_doubled_directions import cc
from search_negative_cubic_mixed import gf2_ranks
from verify_induction_stall_and_cubic import dual
from verify_speyer_ballot_divided_symmetrization import cyc
from verify_speyer_positive_envelope import exact
from verify_speyer_singleton_two_flag_threshold import w2
from search_speyer_high_score_prefix import bits

def ora(R,L,H):
    a=tuple(bits(H^L));s=len(a);r=R[H]-R[L]
    if s+1<2*r:return 0
    E=(1<<(s+1))-1
    masks=[sum(1<<j for i,j in enumerate(a) if k>>i&1) for k in range(1<<s)]
    def f(X):
        k=R[L|masks[X&((1<<s)-1)]]-R[L]
        return min(r,k+(X>>s))
    return exact(r,s+1,cyc(E,f),r)

def top_for_shore(P,inds):
    a=[P[i] for i in inds]; R=gf2_ranks(a); n=len(a)
    k=n-R[-1]
    if k>R[-1]:return 0
    # The primal polynomial equals that of its dual, including the desired coefficient.
    return exact(R[-1],n,cyc(len(R)-1,R.__getitem__),k)

def supports(P):
    S={};T=[sum(1<<i for i in t) for t in combinations(range(len(P)),3) if xor(P[i] for i in t)==0]
    assert len(T)==2 and not T[0]&T[1]
    for m in T:
        D=span(P[i] for i in bits(m))
        C=[i for i in range(len(P)) if not (m>>i)&1]
        for k,r in [(3,2),(7,4),(8,4),(9,5)]:
            for c in combinations(C,k):
                c0=span(P[i] for i in c)
                if len(c0)!=1<<r or c0&D!={0}:continue
                if k==3 and xor(P[i] for i in c):continue
                j=sum(1<<i for i in c)
                price=top_for_shore(P,c)
                if price and j|m not in S:S[j|m]=[price,set()]
                if price:S[j|m][1].add(m)
    return T,S

def flags(P):
    T,S=supports(P);R=dual(gf2_ranks(P));E=len(R)-1
    B={}
    for s,(price,ds) in S.items():
        H=E^s;L=(H-1)&H
        while L:
            if all(R[L|1<<j]>R[L] for j in bits(E^L)) and (old:=ora(R,0,L)*ora(R,L,H)):
                for d in ds:
                    U=L|d if R[L|d]-R[L]==1 else L
                    V=H|d
                    assert ora(R,0,U)*ora(R,U,V)>=old,(P,d,L,H)
                    assert all(R[U|1<<j]>R[U] for j in bits(E^U))
                    assert all(R[V|1<<j]>R[V] for j in bits(E^V))
                    B.setdefault((L,H,price*old),[]).append((d,U,V,price*ora(R,0,U)*ora(R,U,V)))
            L=(L-1)&H
    return T,R,B

def test(P,rrng):
    T,R,FS=flags(P)
    if not FS:return None
    h={}
    # Give all cocircuit points low scores, with controlled cross-triangle hierarchy.
    for pattern in range(6):
        z=rrng.sample([19**j for j in range(len(P))],len(P))
        for i,D in enumerate(T):
            ds=list(bits(D))
            for j,d in enumerate(ds):
                z[d]=-19**(25+j*(3 if pattern>=2 else 1)+i*(1 if pattern%2==0 else -1))
        m={(F,H):w2(R,z,F,H) for F,H in ({(l,h) for l,h,_ in FS}|{(L,H) for rs in FS.values() for _,L,H,_ in rs})}
        d=sum(m[F,H]*w for F,H,w in FS)
        lost=[((F,H,w),max(m[L,U]*W for _,L,U,W in rs)) for (F,H,w),rs in FS.items() if m[F,H]*w>max(m[L,U]*W for _,L,U,W in rs)]
        h[pattern]=(d,len(lost))
        if not lost and d>0:return True,h,z
    return False,h,z

if __name__=="__main__":
    rng=random.Random(8781)
    F={1,2,3,4,8,12,16,32,64}
    nl=ng=0
    for _ in range(100):
        a=set(F)
        while len(a)<14:
            av=sorted(set(range(1,128))-a-{x^y for x in a for y in a})
            if not av:break
            a.add(rng.choice(av))
        a=sorted(a)
        if not cc(a):continue
        x=test(a,rng)
        if not x:continue
        nl+=1;ng+=x[0]
        if not x[0] and any(k[0] for k in x[1].values()):
            print("no tested hierarchy gives termwise copy",a,x[1],flush=True)
            break
    print("termwise certificates",ng,nl,flush=True)
