#!/usr/bin/env python3
"""Sanity check (floating point, not part of the proof) of Theorems A and B for p=2, d=3:
det Cov(K)/|K|^2 is computed from a triangulation, for random bodies near the simplex and near the cube.
Prints the least observed value of (1-Q(K)/Q(P))/(missing volume fraction); it should stay positive."""
import numpy as np
from scipy.spatial import ConvexHull
def Q2(P):
    h=ConvexHull(P); o=P.mean(0); V=0; m=np.zeros(3); S=np.zeros((3,3))
    for s in h.simplices:
        T=np.vstack([o,P[s]]); v=abs(np.linalg.det(T[1:]-T[0]))/6
        c=T.sum(0); V+=v; m+=v*c/4; S+=v*(T.T@T+np.outer(c,c))/20
    m/=V; S=S/V-np.outer(m,m); return np.linalg.det(S)/V**2,V
rng=np.random.default_rng(0)
T=np.vstack([np.zeros(3),np.eye(3)]); C=np.array([[a,b,c] for a in(-1,1) for b in(-1,1) for c in(-1,1)],float)
def supp_poly(W,h):                       # {W x<=h} -> vertices via duality (0 interior)
    H=ConvexHull(W/h[:,None]); E=H.equations; return -E[:,:3]/E[:,3:]
q0,_=Q2(T); worst=9
for t in range(4000):                     # hulls of points near the vertices, plus the facet centroids
    e=10**rng.uniform(-4,-1); P=[]
    for i in range(4):
        for _ in range(rng.integers(1,5)): P.append((1-e*rng.random())*T[i]+0)
        w=rng.dirichlet(np.ones(4)*.7,size=3)*e; P+=[(1-e)*T[i]+x@T for x in w]
        P.append((T.sum(0)-T[i])/3)
    q,v=Q2(np.array(P)); worst=min(worst,(1-q/q0)/(1-6*v))
print('simplex: least relative loss / missing volume =',worst)
q0,_=Q2(C); worst=9
for t in range(4000):
    e=10**rng.uniform(-4,-1); P=[]
    for c in C[:4]:
        for _ in range(rng.integers(1,6)): P.append(c*(1-e*rng.random(3)))
    P+=list(np.eye(3)); P=np.array(P); P=np.vstack([P,-P])
    q,v=Q2(P); worst=min(worst,(1-q/q0)/(1-v/8))
print('cube (symmetric bodies): least relative loss / missing volume =',worst)
