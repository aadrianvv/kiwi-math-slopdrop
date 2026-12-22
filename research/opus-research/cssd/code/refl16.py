# Enumerate all lattice polygons whose lattice points are a subset of one of the three maximal
# reflexive polygons and which have exactly one interior lattice point (the origin).
# Compute exact covering radius; group by an affine-unimodular invariant (b, vertex count, normalized area, mu).
import itertools
from fractions import Fraction as Fr
from poly import facets, lattice_points
from cmu import prep, mu_batch
MAX=[[(-1,-1),(2,-1),(-1,2)], [(-1,-1),(1,-1),(1,1),(-1,1)], [(-1,-1),(3,-1),(-1,1)]]
def area2(V):
    # V in hull order not guaranteed; use shoelace on sorted by angle
    import math
    c=(sum(v[0] for v in V)/len(V),sum(v[1] for v in V)/len(V))
    W=sorted(V,key=lambda v:math.atan2(v[1]-c[1],v[0]-c[0]))
    return abs(sum(W[i][0]*W[(i+1)%len(W)][1]-W[(i+1)%len(W)][0]*W[i][1] for i in range(len(W))))
classes={}
for M in MAX:
    F,verts=facets(M); allp,_=lattice_points(verts,F)
    allp=[tuple(int(x) for x in p) for p in allp if tuple(p)!=(0,0)]
    for r in range(3,len(allp)+1):
        for S in itertools.combinations(allp,r):
            try: F2,v2=facets(list(S))
            except Exception: continue
            a2,ip=lattice_points(v2,F2)
            if [tuple(int(x) for x in p) for p in ip]!=[(0,0)]: continue
            key=tuple(sorted(tuple(int(x) for x in v) for v in v2))
            classes.setdefault(key,None)
keys=list(classes)
mus=mu_batch([prep(list(k)) for k in keys])
inv={}
for k,m in zip(keys,mus):
    F,v=facets(list(k)); a,_=lattice_points(v,F)
    I=(len(a)-1,len(v),area2(list(k)),m)
    inv.setdefault(I,k)
for I in sorted(inv): print(I,inv[I])
print("distinct invariant classes:",len(inv))
