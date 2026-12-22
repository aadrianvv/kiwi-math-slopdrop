"""Test of 5c with split vertices: P a random 8-facet perturbation of the octahedron, K = hull of the facet centroids of P,
(1-delta)P and random points of bd P.  Prints min of  avg_{P-K} q_P - 5 (the proof gives >= 1/6 for small delta, limit value 1/3)."""
import sys; sys.argv=sys.argv[:1]
import numpy as np, io, contextlib, re, os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'ref_numeric.py')).read().split("print('--- Theorems 1, 2")[0]; exec(src)
def facet_centroids(X,a):
    out=[]
    for v in np.vstack([a,-a]):
        f=X[np.abs(X@v-1)<1e-9]; e=np.linalg.svd(v[None])[2][1:]; o=f.mean(0); y=(f-o)@e.T
        out.append(o+mom(y)[1]@e)
    return np.array(out)
a0=np.array([[1,1,1],[1,1,-1],[1,-1,1],[-1,1,1.]])
for eps,dl in ((0,.003),(.01,.003),(.03,.003),(.01,.01),(.03,.03),(.1,.1)):
    m=9;nv=0
    for _ in range(1500):
        a=a0+eps*rng.normal(size=(4,3)); X=fromH(np.vstack([a,-a]),np.ones(8)); X=np.unique(np.round(X,12),axis=0); nv=max(nv,len(X))
        V0,_,M0=mom(X); C=facet_centroids(X,a); t=rng.integers(4)
        p=rng.dirichlet(np.full(len(X),.1),rng.integers(1,8))@X; p/=gauge(X,p)[:,None]
        if t==1: p=X[rng.random(len(X))<.5]
        if t==2: p=X[rng.random(len(X))<.9]
        if t==3: p=X[:0]
        K=np.vstack([(1-dl)*X,C,p,-p]); V,_,M=mom(K)
        if V0-V>1e-8*V0: m=min(m,V0*(3-np.trace(np.linalg.solve(M0,M)))/(V0-V)-5)
    print(f'eps={eps} delta={dl}: max vertices {nv}, min(avg q_P)-5 = {m:.4f}')
