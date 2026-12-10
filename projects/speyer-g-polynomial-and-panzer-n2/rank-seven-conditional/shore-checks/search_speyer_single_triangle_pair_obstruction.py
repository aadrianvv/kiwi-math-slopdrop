#!/usr/bin/env python3
"""Exact bad-exterior classification and pair-coverage probe in rank 7."""
from collections import Counter
import itertools as it
import random

from explore_speyer_single_triangle_rank7_shores import xor, span, rank_con, build

def exteriors(P, p, T):
    m = p & -p
    proj=lambda a:(a^p) if a&m else a
    lift={}
    for a in P:
        if a!=p: lift.setdefault(proj(a),[]).append(a)
    A = set(lift)
    D = proj(next(a for a in T if a!=p))
    uniq = A-{D}
    L2 = {frozenset({0,a,b,a^b}) for a,b in it.combinations(uniq,2) if a^b in uniq}
    spaces = {span(t) for t in it.combinations(uniq,3)}
    spaces = {X:X&uniq for X in spaces if len(X)==8 and len(X&uniq)>=6}
    cube=[]
    for B in it.combinations(A,4):
        if xor(B): continue
        Q=span(B)
        for B0 in it.product(*(lift[v] for v in B)):
            if xor(B0):continue
            for C,C0 in spaces.items():
                if len(C0)==7 and C&Q=={0}:
                    cube.append(frozenset(B0+tuple(lift[v][0] for v in C0)))
    hub=[]
    for C,C0 in spaces.items():
        for B in L2:
            if B&C!={0} or D in span(it.chain(B,C)):continue
            for C1 in it.combinations(C0,6):
                hub.append(frozenset(tuple(lift[D])+tuple(lift[v][0] for v in it.chain(B-{0},C1))))
    return set(cube),set(hub)

def compute(a):
    t = [T for T in it.combinations(a,3) if xor(T)==0]
    assert len(t)==1
    t=t[0]
    out=[]
    for p in t:
        c,h=exteriors(a,p,t)
        cover=Counter(tuple(sorted((x,y))) for e in c|h for x,y in it.combinations(e,2))
        w,xy=min((cover[(x,y)],(x,y)) for x,y in it.combinations(a,2) if p not in (x,y))
        out.append((p,len(c),len(h),w,xy))
    return out

if __name__=='__main__':
    rng=random.Random(9215971)
    init=[
        [1,2,3,5,9,13,17,33,65,49,81,97],
        [1,3,5,7,9,11,13,15,16,32,64,112,50,51],
        [1,2,3,4,8,13,16,32,49,64],
        [1,2,3,4,8,16,32,64]
    ]
    mx=Counter();count=0
    for _ in range(2500):
        b=rng.choice(init)
        a=build(b,rng,rng.randint(17,26))
        if not a:continue
        z=compute(a)
        mn=min(q[3] for q in z)
        if mn not in mx:
            print('PAIR MIN',mn,'P=',a, 'coverage=',z,flush=True)
        mx[mn]+=1;count+=1
        if mn>1 and len(a)<=20 and rank_con(a):
            print('threes-connected obstruction',a,z,flush=True)
            break
    print(count, dict(mx))
