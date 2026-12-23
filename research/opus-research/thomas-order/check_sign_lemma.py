#!/usr/bin/env python3
"""Exhaustive check of the sign-vector lemma used in Lemma 3.1 of PROOF.md, for k = 1, 2, 3 coordinates.
A linear order on a box of Q^k invariant under order automorphisms of every coordinate is a set P of sign vectors
(P disjoint union -P = all nonzero vectors, P closed under all composites).  Claim: P has a leading coordinate i and a sign e with
{s : s_i = e} contained in P.  Also prints the number of P; signed lexicographic orders number k! 2^k."""
import itertools
def comp(a,b):
    return itertools.product(*[(x,) if (x==y or y==0) else ((y,) if x==0 else (-1,0,1)) for x,y in zip(a,b)])
def run(k):
    V=[v for v in itertools.product((-1,0,1),repeat=k) if any(v)]
    neg=lambda v:tuple(-x for x in v)
    half=[v for v in V if v>neg(v)]; sols=0
    def closed(P):   # partial closure test: no composite of members may be 0 or have its negative in P
        for a in P:
            for b in P:
                for c in comp(a,b):
                    if not any(c) or neg(c) in P: return False
        return True
    def rec(i,P):
        nonlocal sols
        if not closed(P): return
        if i==len(half):
            sols+=1
            assert any(all(v in P for v in V if v[j]==e) for j in range(k) for e in (1,-1)),P
            return
        for v in (half[i],neg(half[i])): rec(i+1,P|{v})
    rec(0,frozenset()); return sols
for k in (1,2,3): print("k =",k,"orders:",run(k))
print("ok")
