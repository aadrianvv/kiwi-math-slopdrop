#!/usr/bin/env python3
"""Check an unbounded-proof example with active old/new no-four disjoint losses."""
from itertools import combinations
from explore_speyer_two_triangles_doubled_directions import cc
from explore_speyer_single_triangle_rank7_shores import xor,span
from explore_speyer_disjoint_triangle_simultaneous_geometry import top_for_shore

P=sorted([1,2]+[64+4*x+((x>>1)&1)*((x>>2)&1)+2*((x>>2)&1)*((x>>3)&1) for x in range(16)]+[65,70])
p=1
T1,T2=[s for s in combinations(P,3) if xor(s)==0]
assert T1==(1,64,65) and T2==(2,68,70)
assert not any(xor(s)==p for s in combinations([x for x in P if x!=p],3))
assert cc(P)
t2=span(T2)
ec=[x for x in P if x not in T2 and x!=p]
upper=lower=0
for s in combinations(ec,8):
    S=(p,)+s
    W=span(S)
    if len(W)!=32 or W&t2!={0}:continue
    q=tuple(x^p if x&p else x for x in s)
    new=top_for_shore(S,range(9))
    # A parallel pair can be simplified if present; 4th rank top on fewer than 8 is zero.
    old=1 if len(set(q))==8 else 0
    if new>old:
        if not upper:print("upper witness",S,"old/new",old,new)
        upper+=1
for s in combinations(ec,7):
    W=span(s)
    if len(W)!=16 or W&t2!={0} or p in span(tuple(W)+T2):continue
    x=top_for_shore(s,range(7))
    if x==3:
        if not lower:print("lower support",s)
        lower+=1
print("20-point disjoint-triangle fixture, upper losses",upper,"candidate lower supports",lower)
