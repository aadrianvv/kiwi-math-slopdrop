#!/usr/bin/env python3
"""Independent floating-point cross-check of verify.py (needs numpy; NOT part of the proof).

Different parametrisation: the unknowns are the alternate vertices p0, p2, p4 (p6 = p0+p4-p2) and the odd vertices are
z +- ((p0-z) +- (p2-z))/sqrt 2 with z = (p0+p4)/2.  Every assignment of p0,p2,p4,p6,p1,p3 to edges is solved; there is no
pruning and no rule about collinear vertices.  Then p5, p7 are tested by their distance to the curve.
"""
import sys, itertools, numpy as np
S = 2**.5
half = [(41,-10),(100*S-88,0),(60,-12),(84,-8),(102,1),(60,-2),(47,15),(88*S-100,0),(11,23)]
if "--control" in sys.argv: half[1] = (100*S-88, -1)
V = np.array(half+[(-x,-y) for x,y in half]); m = 18; A = V; B = np.roll(V,-1,0); D = B-A
N = np.stack([-D[:,1], D[:,0]], 1)/np.linalg.norm(D,axis=1)[:,None]; H = (N*A).sum(1)
r = 1/S
co = {0:(1,0,0), 2:(0,1,0), 4:(0,0,1), 6:(1,-1,1)}
# p1 = z + (q0+q2)/sqrt2, p3 = z+(q2-q0)/sqrt2, with q0=(p0-p4)/2, q2 = p2-z
co[1] = (.5+r*(.5-.5), r, .5+r*(-.5-.5)); co[3] = (.5+r*(-.5-.5), r, .5+r*(.5-.5))
co[5] = tuple(2*z-c for z,c in zip((.5,0,.5),co[1])); co[7] = tuple(2*z-c for z,c in zip((.5,0,.5),co[3]))
co = {k: np.array(v) for k,v in co.items()}
def dist(P):   # distance of points P (n,2) to the curve
    d = np.full(len(P), np.inf)
    for i in range(m):
        t = np.clip(((P-A[i])@D[i])/(D[i]@D[i]),0,1); d = np.minimum(d, np.hypot(*(P-A[i]-t[:,None]*D[i]).T))
    return d
F = np.array(list(itertools.product(range(m),repeat=3))); tot = 0; sing = 0; gen = set(); col = set()
for e in itertools.product(range(9),range(m),range(m)):
    rows = {j: (co[j][None,:]*(N@D[list(e)].T), H-(N@(co[j][:,None]*A[list(e)]).sum(0))) for j in (6,1,3)}
    M = np.stack([rows[6][0][F[:,0]], rows[1][0][F[:,1]], rows[3][0][F[:,2]]],1); R = np.stack([rows[6][1][F[:,0]],rows[1][1][F[:,1]],rows[3][1][F[:,2]]],1)
    det = np.linalg.det(M); ok = np.abs(det) > 1e-7; tot += len(F); sing += (~ok).sum()
    s = np.linalg.solve(M[ok], R[ok][:,:,None])[:,:,0]; s = s[((s>-1e-9)&(s<1+1e-9)).all(1)]
    if not len(s): continue
    P = np.stack([A[e[i]]+s[:,i:i+1]*D[e[i]] for i in range(3)],1)
    good = np.ones(len(s),bool)
    for j in (6,1,3,5,7): good &= dist(np.tensordot(P,co[j],axes=(1,0))) < 1e-7
    for Q in P[good]:
        u, w = Q[1]-Q[0], Q[2]-Q[0]; a = u[0]*w[1]-u[1]*w[0]; O = frozenset(tuple(np.round(co[j]@Q,4)+0.) for j in range(8))
        (gen if abs(a) > 1e-6 else col).add(O)
print("systems", tot, "numerically singular (skipped)", sing)
print("octagons of nonzero area:", len(gen), " collinear sets with 8 distinct points:", sum(len(o)==8 for o in col))
