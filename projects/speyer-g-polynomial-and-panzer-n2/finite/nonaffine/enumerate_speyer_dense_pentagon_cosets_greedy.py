#!/usr/bin/env python3
"""Cover high-density nonaffine binary rank-seven caps around a fixed odd pentagon."""
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import sys
F=frozenset((1,2,4,8,15))
I={k:[frozenset(c) for c in combinations(range(16),k)
       if all((a^b) not in F for a,b in combinations(c,2))]
   for k in range(7)}
assert not I[6] and set(I[5])=={frozenset(x^u for x in F) for u in range(16)}
def ct(S):
    return min(tuple(sorted(x^u for x in S)) for u in range(16))
N={k:sorted({frozenset(ct(S)) for S in I[k]},key=lambda S:tuple(sorted(S))) for k in range(3,6)}
@lru_cache(None)
def sumset(A,B):
    return frozenset(a^b for a in A for b in B)
@lru_cache(None)
def allowed(F):
    return tuple(S for k in range(5,0-1,-1) for S in I[k] if S.isdisjoint(F))

def reps(lb):
    # Greedy quotient basis: choose the largest remaining slice outside the
    # span of the earlier directions. Thus d <= b and e,f,g <= c in size.
    # For n>=33, slices of size >=4 span; for n>=29, size >=3 suffice.
    kmin=4 if lb>=33 else 3
    opts=[S for k in range(5,kmin-1,-1) for S in N[k]]
    for a in opts:
      if 5+7*len(a)<lb:continue
      for b in opts:
        if len(b)>len(a) or 5+len(a)+6*len(b)<lb:continue
        for c in opts:
          if len(c)>len(b) or 5+len(a)+2*len(b)+4*len(c)<lb:continue
          for d in allowed(sumset(a,b)):
            if len(d)>len(b):continue
            base=5+len(a)+len(b)+len(c)+len(d)
            if base+3*len(c)<lb:continue
            for e in allowed(sumset(a,c)):
                h0=base+len(e)
                if len(e)>len(c) or h0+2*len(c)<lb:continue
                for f in allowed(sumset(b,c)|sumset(d,e)):
                    if len(f)>len(c) or h0+len(f)+len(c)<lb:continue
                    for g in allowed(sumset(a,f)|sumset(b,e)|sumset(c,d)):
                        s=[F,a,b,d,c,e,f,g]
                        n=h0+len(f)+len(g)
                        if len(g)<=len(c) and n>=lb:
                            yield n,tuple(i*16+x for i,A in enumerate(s) for x in sorted(A))
if __name__=="__main__":
    lb=int(sys.argv[1]);assert lb>=29
    path=Path(sys.argv[2]);path.mkdir(parents=True,exist_ok=True)
    total={n:0 for n in range(lb,41)}
    files={n:(path/f"rep-{n}.txt").open("w") for n in total}
    for n,P in reps(lb):
        print(*P,file=files[n]);total[n]+=1
    for n in total:files[n].close()
    print(total)
