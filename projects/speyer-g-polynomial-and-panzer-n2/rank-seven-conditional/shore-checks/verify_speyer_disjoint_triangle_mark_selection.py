#!/usr/bin/env python3
"""Replay the defect-line choice, separating old pure from impure hubs."""
import itertools as it
import random
from explore_speyer_single_triangle_rank7_shores import xor,span
from explore_speyer_two_triangles_doubled_directions import cc

def inspect(P,T1,T2,p):
    m=p&-p
    proj=lambda a:(a^p) if a&m else a
    lift={proj(a):a for a in P if a not in T1}
    A=set(lift)
    D=proj(next(a for a in T1 if a!=p))
    lines=sorted({frozenset({a,b,a^b}) for a,b in it.combinations(A,2) if a^b in A},key=lambda p:tuple(sorted(p)))
    rg3={span(t) for t in it.combinations(A,3)}
    rg3={X:X&A for X in rg3 if len(X)==8 and len(X&A)>=6}
    cube=[]
    for X,C in rg3.items():
        if len(C)==7 and all(xor(lift[y] for y in B)==p for B in lines if B<=C):
            cube.append(frozenset(lift[x] for x in C))
    pure=set(); impure=set()
    for X,C in rg3.items():
        for B in lines:
            if X&span(B)!={0} or D in span(it.chain(X,B)):continue
            BB=frozenset(lift[x] for x in B)
            for s in it.combinations(C,6):
                CC=frozenset(lift[x] for x in s)
                assert all(xor(lift[y] for y in J)==p for J in lines if J<=set(s))
                if xor(BB)==p:pure.add((BB,CC))
                else:
                    assert BB==frozenset(T2)
                    impure.add((BB,CC))
    return cube,pure,impure

def verify(P):
    T1,T2=[s for s in it.combinations(P,3) if xor(s)==0]
    dat={p:inspect(P,T1,T2,p) for p in T1}
    assert not all(C for C,_,_ in dat.values())
    if any(not C and not H for C,H,_ in dat.values()):return None
    p=next(p for p,(C,H,I) in dat.items() if not C)
    q=next(q for q,(C,H,I) in dat.items() if q!=p and (C or H))
    gs=dat[q][0]
    if not gs:gs=[b for a,b in dat[q][1]]
    X=next(X for S in gs for X in it.combinations(sorted(S-set(T2)),3) if xor(X)==q)
    for B,C in dat[p][1]:
        s=B|C
        if X[0] not in s or X[1] not in s:continue
        assert not {X[0],X[1]}<=B and X[2] not in s
    return tuple((len(c),len(h),len(i)) for c,h,i in dat.values()),p,X

if __name__=="__main__":
    rng=random.Random(8781)
    F={1,2,3,4,8,12,16,32,64}
    k=0
    for _ in range(1200):
        a=set(F); n=rng.randrange(18,26)
        while len(a)<n:
            av=sorted(set(range(1,128))-a-{x^y for x in a for y in a})
            if not av:break
            a.add(rng.choice(av))
        a=sorted(a);z=verify(a)
        k+=1
        if z and cc(a):
            print("actual high-line certificate",a,z,flush=True)
            break
    print("verified selections",k,flush=True)
