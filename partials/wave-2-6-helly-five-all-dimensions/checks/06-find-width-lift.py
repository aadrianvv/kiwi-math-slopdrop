"""Search root-lattice unimodular cubes in the exact 4D witness."""
from itertools import combinations,product
from pathlib import Path
from runpy import run_path
g=run_path(str(Path(__file__).resolve().with_name("06-Helly-five-replay.py"))); V,E=g["V"],g["E"]
L=V|E
def edge(i,j):
    return tuple(int(k==j)-int(k==i) for k in range(5))
edges=list(combinations(range(5),2))
qs={}
for tree in combinations(edges,4):
    R={0}
    for _ in range(4):
        for i,j in tree:
            if i in R or j in R: R.update((i,j))
    if len(R)!=5: continue
    # Fixed orientation suffices; reverse edges by translating the base.
    root=[edge(i,j) for i,j in tree]
    shifts=[tuple(sum(b*w[i] for b,w in zip(bits,root)) for i in range(5)) for bits in product(range(2),repeat=4)]
    for base in sorted(L):
        Q={tuple(a+b for a,b in zip(base,s)) for s in shifts}
        if Q<=L:
            qs[frozenset(Q)]=(base,tree)
qs=list(qs.items())
best=min((len(V & A & B),a,b) for A,a in qs for B,b in qs)
print("Cubes:",len(qs),"best common old vertices:",best)
