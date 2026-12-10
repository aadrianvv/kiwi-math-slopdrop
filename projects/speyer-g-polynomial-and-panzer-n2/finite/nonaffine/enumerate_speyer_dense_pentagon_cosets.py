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
C4={frozenset(ct(S)) for S in I[4]}
@lru_cache(None)
def sumset(A,B):
    return frozenset(a^b for a in A for b in B)
@lru_cache(None)
def allowed(F):
    return tuple(S for k in range(5,0-1,-1) for S in I[k] if S.isdisjoint(F))

def reps(lb):
    for c in [F]+sorted(C4,key=lambda x:tuple(sorted(x))):
        for d in allowed(sumset(F,F)):
            for e in allowed(sumset(F,c)):
                h0=5+len(F)*2+len(c)+len(d)+len(e)
                if h0+10<lb:continue
                for f in allowed(sumset(F,c)|sumset(d,e)):
                    if h0+len(f)+5<lb:continue
                    for g in allowed(sumset(F,f)|sumset(F,e)|sumset(c,d)):
                        s=[F,F,F,d,c,e,f,g]
                        n=h0+len(f)+len(g)
                        if n>=lb:
                            yield n,tuple(i*16+x for i,A in enumerate(s) for x in sorted(A))
if __name__=="__main__":
    lb=int(sys.argv[1]);assert lb>=35
    path=Path(sys.argv[2]);path.mkdir(parents=True,exist_ok=True)
    total={n:0 for n in range(lb,41)}
    files={n:(path/f"rep-{n}.txt").open("w") for n in total}
    for n,P in reps(lb):
        print(*P,file=files[n]);total[n]+=1
    for n in total:files[n].close()
    print(total)
