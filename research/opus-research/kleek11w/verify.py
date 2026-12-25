#!/usr/bin/env python3
"""Checks for PROOF.md.
 A) exact (Fractions): the n+1 vectors hit random pairs (y, normal) of the simplex prism, including
    vertices/ridges; opposite relative-interior facet points for all pairs of its n+2 facets.
 B) floating point sanity check of Theorem 1 on random polytopes (2n-1 vectors)."""
from fractions import Fraction as F
import random, itertools, sys
random.seed(1)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def simp(k,sup):               # random rational probability vector on support sup, length k
    w={i:random.choice([1,1,1,2,5,50,1000]) for i in sup}; s=sum(w.values())
    return [F(w.get(i,0),s) for i in range(k)]
def A(n,N):
    # E^n = {z in R^n : sum z = 0} x R ; simplex vertices p_i = e_i - (1/n) 1, i = 0..n-1
    d=n-1; one=F(1,n)
    p=[[F(int(i==j))-one for j in range(n)] for i in range(n)]
    sig=F(1,2*n*n)
    X=[[-c for c in p[k]]+[-sig] for k in range(n)]+[[F(0)]*n+[F(1)]]
    for _ in range(N):
        t=random.choice([F(1),F(-1),F(random.randint(-99,99),100)])
        J=random.sample(range(n),random.randint(1,n)); Z=[i for i in range(n) if i not in J]
        b=simp(n,J); y=[c-one for c in b]+[t]
        if Z and random.random()<.85:
            Z=random.sample(Z,random.randint(1,len(Z))); g=simp(n,Z); m=[one-c for c in g]
            s=F(0) if abs(t)<1 else t*random.choice([F(0),F(1,1000),F(1),F(50)])
        else:
            if abs(t)<1: continue
            m=[F(0)]*n; s=t
        v=m+[s]
        # v is an outer normal at y: compare with all vertices of the prism
        assert all(dot(v,y)>=dot(v,q+[e]) for q in p for e in (F(1),F(-1)))
        assert any(dot(x,y)>0 and dot(x,v)>0 for x in X),(y,v)
    # opposite points: side i <-> side j, side i <-> top/bottom, top <-> bottom
    def side(i,z):  # relative interior of side facet i (coordinates b, height)
        b=[c+one for c in z[:n]]; return b[i]==0 and all(b[j]>0 for j in range(n) if j!=i) and abs(z[n])<1
    def cap(e,z): return z[n]==e and all(c+one>0 for c in z[:n])
    for i,j in itertools.combinations(range(n),2):
        b=[F(1)]*n; b[i]=F(0); b[j]=F(2*n); s=sum(b); z=[c/s-one for c in b]+[F(0)]
        lam=one/z[j]; assert side(i,z) and side(j,[-lam*c for c in z])
    for i in range(n):
        q=[F(1,n-1)-one if j!=i else -one for j in range(n)]
        for e in (F(1),F(-1)):
            s=F(2*n-1,2*n); z=q+[-e*s]; assert side(i,z) and cap(e,[-c/s for c in z])
    assert cap(1,[F(0)]*n+[F(1)]) and cap(-1,[F(0)]*n+[F(-1)])
for n in range(3,9): A(n,4000)
print("A ok: n=3..8, simplex prism hit by n+1 vectors; n+2 facets pairwise opposite")
import numpy as np
from scipy.spatial import ConvexHull
rng=np.random.default_rng(3)
for n in (2,3,4,5):
    for t in range(8):
        while True:
            V=rng.normal(size=(3*n,n))*np.exp(rng.uniform(-.7,.7,n)); H=ConvexHull(V)
            if (H.equations[:,-1]<-1e-2).all(): break
        V=V[H.vertices]; y0=V[np.linalg.norm(V,axis=1).argmax()]
        Q=np.linalg.qr(np.column_stack([y0,rng.normal(size=(n,n-1))]))[0]
        if Q[:,0]@y0<0: Q[:,0]*=-1
        H=ConvexHull(V); P=[];M=[]
        for _ in range(6000):
            f=rng.integers(len(H.simplices)); s=list(H.simplices[f]); r=rng.integers(1,n+1)
            S=[s[i] for i in rng.permutation(n)[:r]]
            G=[g for g in range(len(H.simplices)) if set(S)<=set(H.simplices[g])]
            y=rng.dirichlet(.4*np.ones(r))@V[S]; m=rng.dirichlet(.4*np.ones(len(G)))@H.equations[G,:-1]
            P.append(y/np.linalg.norm(y)); M.append(m/np.linalg.norm(m))
        P=np.array(P);M=np.array(M)
        for d in 10.0**-np.arange(0,12):
            X=[-Q[:,0]]+[s*Q[:,i]+d*Q[:,0] for i in range(1,n) for s in (1,-1)]
            X=np.array(X); v=np.minimum(P@X.T,M@X.T).max(1).min()
            if v>0: break
        else: print("B FAIL",n,t); sys.exit(1)
print("B ok: 2n-1 vectors hit all sampled pairs, n=2..5")
