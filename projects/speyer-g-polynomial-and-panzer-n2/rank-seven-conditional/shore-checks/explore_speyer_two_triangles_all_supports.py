#!/usr/bin/env python3
"""Overapproximate the complete five marked loss support types, shared triangles."""
import itertools as it
import json
import sys
import random
from explore_speyer_single_triangle_rank7_shores import xor, build
from search_speyer_high_score_prefix import binspan, bits, certify
from explore_speyer_two_triangles_dependent_supports import both_pairs

def all_supports(P,p):
   a,q,base=both_pairs(P,p)
   S={k:{v for v,t in base.items() if t==k} for k in (2,3,4)}
   S[1]=set();S[5]=set()
   lifts={}
   for i,x in enumerate(q):lifts.setdefault(x,[]).append(i)
   A=set(lifts); u={x for x in A if len(lifts[x])==1}; D=A-u
   R3={binspan(s) for s in it.combinations(A,3)}
   R3={w:tuple(x for x in A if (w>>x)&1) for w in R3 if w.bit_count()==8}
   cubes=[(w,z) for w,z in R3.items() if len(z)==7 and set(z)<=u]
   for b in it.combinations(A,4):
      if xor(b):continue
      w=binspan(b)
      for c,z in cubes:
         if w&c!=1:continue
         az=tuple(lifts[x][0] for x in z)
         for bb in it.product(*(lifts[x] for x in b)):
            if xor(a[i] for i in bb)==0:S[1].add(tuple(sorted(az+bb)))
   triangles=[(binspan(s),s) for s in it.combinations(A,3) if not xor(s)]
   for cw,z in R3.items():
      if len(z)<6:continue
      for bw,b in triangles:
         if cw&bw!=1:continue
         wb=binspan(bits(cw|bw))
         for d in D:
            if (wb>>d)&1:continue
            for c in it.combinations(z,6):
               for s in it.product(*(lifts[x] for x in b+c)):
                  S[5].add(tuple(sorted(s+tuple(lifts[d]))))
   return a,q,S

if __name__=="__main__":
   rng=random.Random(87801)
   F=[1,2,3,4,5,8,16,25,32,64]
   h={}; counts=[0]*5
   for i in range(500):
      a=set(F); num=rng.randrange(16,23)
      while len(a)<num:
         forbidden={x^y for x,y in it.combinations(a,2)} | a
         av=[x for x in range(1,128) if x not in forbidden]
         if not av: break
         a.add(rng.choice(av))
      if len(a)<num:continue
      a=sorted(a)
      e,q,S=all_supports(a,1)
      r,n=certify(q,set.union(*S.values()),10000)
      for j in range(5): counts[j]+=len(S[j+1])
      k=(None if r is None else len(r))
      if k not in h: print(k,a,dict((t,len(s)) for t,s in S.items()),r,n,flush=True)
      h[k]=h.get(k,0)+1
   print(h,counts,flush=True)
