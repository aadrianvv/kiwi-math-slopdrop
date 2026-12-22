import numpy as np
from itertools import product
from math import factorial
from scipy.spatial import HalfspaceIntersection, ConvexHull
from search import F
rng=np.random.default_rng(5)
c4=np.array([v for v in product((-1,1),repeat=4) if v[0]>0],float)
F0=F(c4); b=-9;cnt=0
for k in range(3000):
    e=10**rng.uniform(-3,-1.3)
    f=F(c4+e*rng.normal(size=c4.shape))-F0; b=max(b,f); cnt+=f>0
print('cross4 with 16 perturbed facets: max F-F0',b,'positive count',cnt)
def G(A,h):
    n=A.shape[1]
    P=HalfspaceIntersection(np.c_[A,-h],np.zeros(n)).intersections
    H=ConvexHull(P); T=P[H.simplices]; d=np.abs(np.linalg.det(T))/factorial(n); V=d.sum()
    s=T.sum(1); m=(d[:,None]*s).sum(0)/(n+1)/V
    M=(np.einsum('k,kai,kaj->ij',d,T,T)+np.einsum('k,ki,kj->ij',d,s,s))/((n+1)*(n+2))/V-np.outer(m,m)
    return np.linalg.slogdet(M)[1]-2*np.log(V)
for n in (3,4):
    E=np.eye(n+1)-1/(n+1); U=np.linalg.svd(E)[0][:,:n]; A=-U; h=np.ones(n+1); f0=G(A,h); verts=n*-A/((A**2).sum(1)[:,None])  # simplex
    verts=HalfspaceIntersection(np.c_[A,-h],np.zeros(n)).intersections; b=-9
    for k in range(2000):
        e=10**rng.uniform(-3,-1); W=rng.normal(size=(rng.integers(0,6),n)); H=(W@verts.T).max(1) if len(W) else np.zeros(0)
        b=max(b,G(np.vstack([A+e*rng.normal(size=A.shape),W]),np.r_[h+e*rng.normal(size=n+1),H*(1-e*rng.uniform(0,1,len(W)))])-f0)
    print('simplex',n,'max over perturbations',b)
