from itertools import product
from collections import Counter
from functools import lru_cache
S=(-1,1)
V=[(x,a,b,0,0) for x,a,b in product(S,repeat=3)]
V += [(0,0,a,b,0) for a,b in product(S,repeat=2)]
V += [(0,a,0,0,b) for a,b in product(S,repeat=2)]
U=[(x,0,0,a,b) for x,a,b in product(S,repeat=3)]
U += [(0,a,0,b,0) for a,b in product(S,repeat=2)]
U += [(0,0,a,0,b) for a,b in product(S,repeat=2)]
cuts=[frozenset(v for v in V if sum(a*b for a,b in zip(u,v))==1)
      for u in U]
@lru_cache(None)
def counts(R):
    if not R:return Counter({0:1})
    W={R&f for f in cuts}-{R}
    marked=len({v[0] for v in R if v[0]})==1
    C=Counter()
    for T in W:
        if not any(T<H for H in W):
            for r,a in counts(T).items():C[r+marked]+=a
    return C
print(sorted(counts(frozenset(V)).items()))
