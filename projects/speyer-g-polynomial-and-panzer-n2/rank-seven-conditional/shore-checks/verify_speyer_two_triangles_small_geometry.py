#!/usr/bin/env python3
"""Compare nongraphic prefix criteria to actual two-flag geometry on a tiny fixture."""
from itertools import combinations
from random import Random
from explore_speyer_two_triangles_all_supports import all_supports
from search_speyer_high_score_prefix import certify
from search_negative_cubic_mixed import gf2_ranks
from verify_induction_stall_and_cubic import dual
from verify_speyer_singleton_two_flag_threshold import w2
from verify_speyer_ballot_divided_symmetrization import cyc
from verify_speyer_positive_envelope import exact

P=[1,2,3,4,5,16,32,49,88,99,101,114,121,127]
def ordinary(R,L,H):
    a=tuple(j.bit_length()-1 for j in (1<<i for i in range(H.bit_length()) if (H^L)>>i&1))
    s=len(a); r=R[H]-R[L]
    if s!=2*r-1:return 0
    E=(1<<(s+1))-1
    masks=[sum(1<<j for i,j in enumerate(a) if k>>i&1) for k in range(1<<s)]
    def f(X):
        k=R[L|masks[X&((1<<s)-1)]]-R[L]
        return min(r,k+(X>>s))
    return exact(r,s+1,cyc(E,f),r)

if __name__=="__main__":
    a,q,S=all_supports(P,1)
    assert {k:len(v) for k,v in S.items()}=={2:3,3:0,4:0,1:0,5:0}
    assert certify(q,set.union(*S.values()),100000)==(None,4)
    R=dual(gf2_ranks(q)); E=len(R)-1
    flags=[]
    for s in sorted(S[2]):
        H=E^sum(1<<i for i in s)
        L=H-1&H
        w=[]
        while L:
            if all(R[L|1<<j]>R[L] for j in range(len(a)) if not (L>>j)&1):
                g=ordinary(R,0,L)*ordinary(R,L,H)
                if g:w.append((L,H,g))
            L=L-1&H
        flags.append(w)
    print("live local flag candidates per terminal",list(map(len,flags)),flush=True)
    rng=Random(81)
    hist={}
    for _ in range(50):
        z=rng.sample([11**i for i in range(len(a))],len(a))
        s=tuple(sum(w2(R,z,L,H)*g for L,H,g in W) for W in flags)
        hist[s]=hist.get(s,0)+1
        if not any(s):
            print("all actual negative terms vanish for score order",sorted(a,key=lambda x:z[a.index(x)],reverse=True),flush=True)
            break
    print(hist,flush=True)
