#!/usr/bin/env python3
"""Replay the three-highest support argument on motifs at all three marks."""
import itertools as it
import sys
from search_speyer_single_triangle_pair_obstruction import exteriors
from explore_speyer_single_triangle_rank7_shores import xor, span

def rank_con_small(a):
    s=frozenset(a)
    for x in s:
        assert len(span(s-{x}))==128
    for r in (2,3,4):
        for u in set(span(S) for S in it.combinations(s,r)):
            if len(u)!=2**r:continue
            b=s-u
            assert len(b)>=2 and len(span(b))>=2**(9-r)
    return True

def choose(a):
    T,=[t for t in it.combinations(a,3) if xor(t)==0]
    D={}
    for s in it.combinations(set(a)-set(T),3):
        q=xor(s)
        if q in T:D.setdefault(q,tuple(sorted(s)))
    if len(D)<=1:return next(p for p in T if p not in D), None
    for p in T:
        cubes,hubs=exteriors(a,p,T)
        if not cubes:return p,next(v for q,v in D.items() if q!=p)
    assert False,'cube obstruction'

def verify(a,verbose=False):
    T,=[t for t in it.combinations(a,3) if xor(t)==0]
    p,top=choose(a)
    cubes,hubs=exteriors(a,p,T)
    assert not cubes
    if not top:
        assert not hubs
        return p,0
    m=p&-p
    project=lambda z:(z^p) if z&m else z
    order=sorted(set(a)-{p}-set(top))+list(top[::-1])
    pos={x:i for i,x in enumerate(order)}
    for H in hubs:
        basis=[]
        for x in order:
            if x in H and project(x) not in span(project(y) for y in basis):
                basis.append(x)
        assert any(
          x not in H and project(x) in span(project(y) for y in basis if pos[y]<pos[x])
          for x in top
        ),(a,p,top,H)
    return p,len(hubs)

if __name__=='__main__':
    fixture=[1,2,3,5,9,13,17,21,25,33,38,42,45,54,58,65,73,79,89,95,97,102,106,124]
    assert rank_con_small(fixture)
    print('24-point three-hub fixture:', [tuple(len(t) for t in exteriors(fixture,p,(1,2,3))) for p in (1,2,3)], verify(fixture))
    if len(sys.argv)>1:
        n=hub=0
        for line in open(sys.argv[1]):
            a=list(map(int,line.split()[2:]))
            p,c=verify(a)
            n+=1; hub+=c
        print(n,'fixtures,',hub,'hub exteriors excluded by three highest scores')
