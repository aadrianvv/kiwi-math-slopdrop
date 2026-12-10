#!/usr/bin/env python3
"""Active cube and non-affine outer support for the three common triangle theorem."""
from itertools import combinations
from random import Random
from explore_speyer_single_triangle_rank7_shores import xor,span
from explore_speyer_two_triangles_doubled_directions import cc

def choose(S,rng):
    while len(S)<20:
        bad=S|{x^y for x in S for y in S}
        av=sorted(set(range(1,128))-bad)
        if not av:return None
        S.add(rng.choice(av))
    A=sorted(S)
    return A if cc(A) else None

def verify(P):
    assert [t for t in combinations(P,3) if xor(t)==0]==[(1,16,17),(1,32,33),(1,64,65)]
    D=span((16,32,64)); Q={x:x&~1 for x in P if x!=1}
    core=[x for x in Q if Q[x] not in D]
    two=next((x,y) for x,y in combinations(core,2) if Q[x]^Q[y] in D)
    K=(3,5,7,9,11,13,15); B=(16,32,64,112)
    assert set(K+B)<=set(P)
    assert len(span(K))==16 and len(span(Q[x] for x in K))==8
    assert xor(B)==0 and span(Q[x] for x in B)&span(Q[x] for x in K)=={0}
    assert Q[112]==16^32^64
    nonattached=[x for x in P if x not in (1,)+K+B and Q[x] in span(B)]
    assert nonattached==[17,33,65]
    assert len(set(two)&set(K))<=1
    print("P",P)
    print("two core highest scores after anchors",two)
    print("cube source: exactly three low blockers",nonattached)
    print("nonaffine upper: both core scores cannot lie in its fixed complement")

if __name__=="__main__":
    rng=Random(1152)
    root={1,3,5,7,9,11,13,15,16,17,32,33,64,65,112}
    for _ in range(40):
        A=choose(set(root),rng)
        if A:
            verify(A)
            import sys
            if len(sys.argv) == 3 and sys.argv[1] == "--export":
                open(sys.argv[2], "w").write(" ".join(map(str, A)) + "\n")
            break
    else:assert False
