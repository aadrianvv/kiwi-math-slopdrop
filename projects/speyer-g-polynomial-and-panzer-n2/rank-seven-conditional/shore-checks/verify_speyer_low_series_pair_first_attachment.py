#!/usr/bin/env python3
"""Replay geometric inflation when a globally series pair has very low scores."""
from random import Random
from explore_speyer_two_triangles_first_attachment import caps
from verify_speyer_two_triangles_small_geometry import P,ordinary,w2,all_supports,gf2_ranks,dual
from search_speyer_high_score_prefix import bits
from verify_speyer_positive_first_halfline_slice import two_sweeps

Z=[1,2,3,4,5,8,16,25,32,53,60,64,75,76]
rng=Random(81)
if __name__=="__main__":
    n=positive=0
    for J in [P,Z]:
        a,q,S=all_supports(J,1); N=dual(gf2_ranks(q))
        F=caps(a,q,S,N); d=[a.index(2),a.index(3)]
        assert N[(1<<d[0])|(1<<d[1])]==2
        for _ in range(30):
            # Two smallest powers of 11 are lower than all old scores by a
            # multiplicative separation; for an absolute low-score check use
            # negative scores and the exact rational two-ray enumeration.
            z=rng.sample([11**i for i in range(len(a))],len(a))
            z[d[0]]=-11**18;z[d[1]]=-11**22
            for source,rr in F:
                x=w2(N,z,*source);y=w2(N,z,*rr[0])
                assert y>=x,(a,z,source,rr[0],x,y)
                n+=1;positive+=x>0
    print(n,"source/receiver pairs,",positive,"positive sources, all paid by first attachment")
