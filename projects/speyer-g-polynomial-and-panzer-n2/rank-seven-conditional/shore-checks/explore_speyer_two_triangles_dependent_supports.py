#!/usr/bin/env python3
"""Loss types 2–4 (both contracted parallel pairs) in the shared-mark rank-seven case."""
import itertools as it
import json
import sys
from search_speyer_high_score_prefix import binspan, bits, certify
from explore_speyer_single_triangle_rank7_shores import xor

def rank4_seven_positive_dual_top(V):
    # The dual column labels are the memberships of the three fundamental
    # dependency words. Nonzero rank-three top needs at least six distinct
    # nonzero columns after removing repeats; six gives K4, seven gives Fano.
    row={}
    ker=[]
    for i,x in enumerate(V):
        b=1<<i
        while x:
            k=x.bit_length()-1
            if k not in row:
                row[k]=x,b
                break
            u,v=row[k];x^=u;b^=v
        if not x:ker.append(b)
    assert len(ker)==3
    d={sum(((b>>i)&1)<<j for j,b in enumerate(ker)) for i in range(7)}
    return 0 not in d and len(d)>=6

def both_pairs(P,p,exact=True):
    T=[t for t in it.combinations(P,3) if xor(t)==0]
    assert len(T)==2 and all(p in t for t in T)
    a=[x for x in P if x!=p]
    v=p&-p
    Q=[x^p if x&v else x for x in a]
    d={i for i,x in enumerate(a) if any(x in t for t in T)}
    assert len(d)==4
    D=binspan(Q[i] for i in d)
    e=[i for i in range(len(a)) if i not in d]
    assert len({Q[i] for i in e})==len(e)
    all_support={}
    for k,j in [(2,3),(3,6),(4,7)]:
        W={binspan(Q[i] for i in c) for c in it.combinations(e,k)}
        W=[w for w in W if w.bit_count()==1<<k and w&D==1]
        for w in W:
            near=[i for i in e if w>>Q[i]&1]
            for s in it.combinations(near,j):
                if binspan(Q[i] for i in s)!=w:continue
                if exact and k==4 and not rank4_seven_positive_dual_top([Q[i] for i in s]):continue
                all_support[tuple(sorted(d|set(s)))]=k
    return a,Q,all_support

if __name__=='__main__':
    J=json.load(sys.stdin if len(sys.argv)<2 else open(sys.argv[1]))
    a,q,S=both_pairs(J["columns"],J["mark"])
    r,n=certify(q,S)
    print(json.dumps({"input_nonmark_columns":a,"projected_columns":q,"counts":{k:sum(z==k for z in S.values()) for k in (2,3,4)},
        "high_prefix_indices":r,"high_prefix_columns":None if r is None else [a[j] for j in r],
        "search_states":n,
        "exteriors":list(S)}))
