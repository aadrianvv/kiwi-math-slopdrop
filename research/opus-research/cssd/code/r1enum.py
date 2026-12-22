# Exhaustive enumeration of the residual family R1 (see STATUS): lattice 3-polytopes P whose projection
# along e3 is one of the three reflexive polygons with covering radius 1, with P = conv of vertical
# integer segments over the lattice points of Q (segments over vertices of Q mandatory), every vertical
# segment of length <= 2, normalised by translation along e3 and integral shears (x,y,s)->(x,y,s+l(x,y)).
# For every such P with at least two interior lattice points we compute the exact covering radius.
import itertools, sys
from fractions import Fraction as Fr
from poly import facets, lattice_points
from cmu import prep, mu_batch
from proj import diff_body, chord
def segs(lo,hi):
    return [(a,b) for a in range(lo,hi+1) for b in range(a,min(a+2,hi)+1)]
def configs(name):
    if name=="Delta3":
        v1,v2,v3,o=(1,0),(0,1),(-1,-1),(0,0)
        for a3 in range(3):
            for d1,d2,d3 in itertools.product(range(3),repeat=3):
                base=[(v1,0,d1),(v2,0,d2),(v3,a3,a3+d3)]
                for s0 in [None]+segs(-2,3):
                    yield base+([(o,)+s0] if s0 else [])
    if name=="T2":
        A,B,C,M,o=(-1,-1),(-1,1),(1,0),(-1,0),(0,0)
        for aB in range(4):
            for dA,dB,dC in itertools.product(range(3),repeat=3):
                base=[(A,0,dA),(B,aB,aB+dB),(C,0,dC)]
                for sM in [None]+segs(-2,4):
                    for s0 in [None]+segs(-2,4):
                        yield base+([(M,)+sM] if sM else [])+([(o,)+s0] if s0 else [])
    if name=="D":
        E,G,mE,mG,o=(1,0),(1,-1),(-1,0),(-1,1),(0,0)
        for amE in range(2):
            for amG in range(-5,7):
                for dd in itertools.product(range(3),repeat=4):
                    base=[(E,0,dd[0]),(G,0,dd[1]),(mE,amE,amE+dd[2]),(mG,amG,amG+dd[3])]
                    for s0 in [None]+segs(-6,7):
                        yield base+([(o,)+s0] if s0 else [])
name=sys.argv[1]
seen=set(); inputs=[]; meta=[]; edge=0; total=0
B=Fr(4,3)
for cfg in configs(name):
    total+=1
    pts=set()
    for (y,a,b) in cfg:
        pts.add((y[0],y[1],a)); pts.add((y[0],y[1],b))
    pts=sorted(pts)
    try: F,verts=facets(pts)
    except Exception: continue
    key=tuple(sorted(tuple(int(x) for x in v) for v in verts))
    if key in seen: continue
    seen.add(key)
    allp,ip=lattice_points(list(key),F)
    if len(ip)<2: continue
    w=chord(diff_body(list(key)),(0,0,1))
    inputs.append(prep(list(key))); meta.append((key,len(ip),w))
print(name,"configs",total,"distinct polytopes",len(seen),"with >=2 interior points",len(inputs),flush=True)
mus=[]
for i in range(0,len(inputs),200): mus+=mu_batch(inputs[i:i+200])
worst=max(zip(mus,meta),key=lambda t:t[0])
bad=[(m,mt) for m,mt in zip(mus,meta) if m>B]
print("max mu",worst[0],"at",worst[1]); print("violations",len(bad))
# summarise by (k, w<3)
from collections import Counter
print(Counter((mt[1], mt[2]<3, m<=B) for m,mt in zip(mus,meta)))
