#!/usr/bin/env python3
"""Find/check common-mark examples where doubled quotient directions kill the debts."""
import random
from collections import defaultdict
from explore_speyer_two_triangles_all_supports import all_supports
from search_speyer_high_score_prefix import binspan, bits
from explore_speyer_single_triangle_rank7_shores import span

def doubled_structure(P,p):
    a,q,S=all_supports(P,p)
    d=[q[a.index(x)] for x in a if q.count(q[a.index(x)])==2]
    U=tuple(bits(binspan(d)))
    D=set(U)
    groups=defaultdict(list)
    for j,x in enumerate(q):
        if x not in D:groups[min(x^v for v in U)].append(j)
    assert all(len(L)<=2 for L in groups.values())
    doubles=[tuple(L) for L in groups.values() if len(L)==2]
    doubled_indices=set().union(*map(set,doubles))
    good=bool(doubles) and not S[1] and not S[5] and all(doubled_indices.intersection(H) for H in S[2]|S[3])
    return good, a, q, S, doubles

def certifies(q,S,doubles):
    prefix=[x for c in doubles for x in c]
    for H in set.union(*S.values()):
        W=binspan(q[i] for i in H)
        prev=set()
        found=False
        for x in prefix:
            if x not in H:
                if (W>>q[x])&1:
                    found=True;break
            else:
                prev.add(x)
                if binspan(q[i] for i in H if i not in prev)!=W:break
        assert found, H
    return prefix

def cc(a):
    s=frozenset(a)
    for x in s:
        if len(span(s-{x}))!=128:return False
    import itertools as it
    for r in (2,3,4):
        for w in set(span(S) for S in it.combinations(s,r)):
            if len(w)==2**r and len(span(s-w))<2**(9-r):return False
    return True

if __name__=="__main__":
    rng=random.Random(87823)
    F={1,2,3,4,5,8,16,25,32,64}
    choices=0
    for i in range(500):
        a=set(F); num=rng.randrange(18,25)
        while len(a)<num:
            bad={x^y for x in a for y in a if x!=y}|a
            av=[x for x in range(1,128) if x not in bad]
            if not av:break
            a.add(rng.choice(av))
        good,e,q,S,ds=doubled_structure(sorted(a),1)
        if not good: continue
        choices+=1
        H=certifies(q,S,ds)
        if S[2] and cc(a):
            print("points",sorted(a))
            print("supports",{k:len(S[k]) for k in sorted(S)},"doubled groups",[[e[x] for x in g] for g in ds])
            print("certified top scores",[e[x] for x in H])
            break
    print("verified structural certificates",choices)
