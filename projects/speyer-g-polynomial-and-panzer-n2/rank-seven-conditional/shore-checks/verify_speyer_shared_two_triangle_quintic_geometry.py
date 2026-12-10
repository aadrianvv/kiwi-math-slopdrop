#!/usr/bin/env python3
"""Check marked rank-seven near-balanced cube and one-pair hub receivers."""
import random
from itertools import permutations
from explore_speyer_two_triangles_all_supports import all_supports
from explore_speyer_two_triangles_doubled_directions import cc
from search_speyer_high_score_prefix import binspan,bits
from search_negative_cubic_mixed import gf2_ranks
from verify_induction_stall_and_cubic import dual
from explore_speyer_strict_three_flag_receiver_geometry import w3

def make(base,key,n=15):
    s=set(base)
    while len(s)<n:
        xx={a^b for a in s for b in s if a!=b}
        av=sorted(set(range(1,128))-s-xx)
        if not av:return None
        s.add(key.choice(av))
    a=sorted(s)
    return a if cc(a) else None

def defect_shores(a,q,s,t,hi):
    if t==1:
        target=set(s)
        ds=[w for w in set(binspan(q[j] for j in c) for c in __import__('itertools').combinations(s,3)) if w.bit_count()==8]
        for w in ds:
            C={j for j in s if w>>q[j]&1}
            B=target-C
            if len(C)==7 and len(B)==4 and hi<=B:return C,B
    else:
        for i in hi:
            D={j for j in s if q[j]==q[i]}
            if len(D)==2:return D
    return None

def test(P,key,t,prs,reps=10):
    a,q,S=all_supports(P,1);N=dual(gf2_ranks(q));E=len(N)-1
    ai=[a.index(x) for x in prs];bi=[a.index(x^1) for x in prs]
    hi=set(ai)
    val=[]
    for s in S[t]:
        if not hi<=set(s):continue
        X=defect_shores(a,q,s,t,hi)
        if X:val.append((E^sum(1<<j for j in s),X))
    sums=[0,0,0,0,0]
    for _ in range(reps):
        z=key.sample([19**i for i in range(len(a))],len(a))
        z[ai[0]],z[ai[1]]=19**17,19**16
        z[bi[0]],z[bi[1]]=-19**25,-19**27
        receivers=set()
        for H,X in val:
            debt=credit=0
            for j,k,l in permutations(bits(H)):
                F=1<<j;G=F|(1<<k);b=1<<l
                m=w3(N,z,F,G,H)
                debt+=m
                if t==1:
                    for side,Q in enumerate(X):
                        D=sum(1<<p for p in Q)
                        if N[G|D]!=N[H|D]:continue
                        W=(F,G,H|D)
                        k0=w3(N,z,*W)
                        if k0:
                            assert W not in receivers,(P,t,X,W)
                            receivers.add(W)
                        credit+=k0;sums[3+side]+=k0
                else:
                    D=sum(1<<p for p in X)
                    ff,gg,hh=F,G,H
                    if N[F|D]==N[F]+1:ff|=D
                    if N[G|D]==N[G]+1:gg|=D
                    hh|=D
                    W=(ff,gg,hh)
                    k0=w3(N,z,*W)
                    assert k0>=m,(P,t,X,z,W,k0,m)
                    if k0:
                        assert W not in receivers,(P,t,X,W)
                        receivers.add(W)
                    credit+=k0
            assert credit>=debt,(P,t,X,z,credit,debt)
            sums[0]+=1;sums[1]+=debt;sums[2]+=credit
    return sums

if __name__=="__main__":
    rng=random.Random(67)
    seed=[1,3,5,7,9,11,13,15,16,17,32,33,64,112]
    for _ in range(60):
        p=make(seed,rng)
        if p:
            a=test(p,rng,1,[16,32],12);print("cube fixture",p,a,flush=True)
            if a[1]:break
    seed=[1,2,3,4,5,8,16,25,32,64]
    for _ in range(3000):
        p=make(seed,rng)
        if p:
            a=test(p,rng,5,[2,4],5)
            if a[0]:
                print("hub fixture",p,a,flush=True)
                if a[1]:break
