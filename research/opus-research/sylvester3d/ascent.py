#!/usr/bin/env python3
"""Exploration (floating point, stochastic). Gradient ascent of S(K) over vertex sets in R^3.
dS = sum_F int_F (4g-5S)(y) * (normal speed) dy  for |K|=1.  usage: ascent.py nvert nstarts seed"""
import sys, numpy as np
from scipy.spatial import ConvexHull
MT=13/720-np.pi**2/15015
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
def norm(P):                       # hull, isotropic position, volume one
    for _ in range(2):
        h=ConvexHull(P); P=P[h.vertices]; h=ConvexHull(P); o=P.mean(0); v=[];c=[];Sg=0
        for s in h.simplices:
            T=np.vstack([o,P[s]]);w=abs(np.linalg.det(T[1:]-T[0]))/6;q=T.sum(0);v.append(w);c.append(w*q/4);Sg=Sg+w*(T.T@T+np.outer(q,q))/20
        V=sum(v);m=sum(c)/V;Sg=Sg/V-np.outer(m,m);L=np.linalg.cholesky(np.linalg.inv(Sg));P=(P-m)@L
        P=P/ConvexHull(P).volume**(1/3)
    return P
def sample(P,h,N):
    o=P.mean(0);T=P[h.simplices]-o;w=np.abs(np.linalg.det(T));w/=w.sum()
    k=rng.choice(len(w),N,p=w);b=rng.dirichlet([1]*4,N)[:,:3];return o+np.einsum('ni,nij->nj',b,T[k])
def S(P,N=2000000):
    h=ConvexHull(P);tot=0;t2=0;n=0
    while n<N:
        X=sample(P,h,4*250000).reshape(-1,4,3);d=np.abs(np.einsum('ni,ni->n',X[:,1]-X[:,0],np.cross(X[:,2]-X[:,0],X[:,3]-X[:,0])))/6/h.volume
        tot+=d.sum();t2+=(d*d).sum();n+=len(d)
    m=tot/n;return m,((t2/n-m*m)/n)**.5
def grad(P,N=30000,q=60):
    h=ConvexHull(P);X=sample(P,h,3*N).reshape(-1,3,3)
    A=X[:,0];n=np.cross(X[:,1]-A,X[:,2]-A);off=np.einsum('ni,ni->n',n,A)
    b=rng.dirichlet([1]*3,q);G=np.zeros_like(P)
    F=P[h.simplices];Y=np.einsum('qi,fij->fqj',b,F)            # facet points
    g=np.abs(Y.reshape(-1,3)@n.T-off).mean(1).reshape(len(F),q)/6
    ar=np.linalg.norm(np.cross(F[:,1]-F[:,0],F[:,2]-F[:,0]),axis=1)/2
    # estimate S so that the scaling derivative vanishes: sum int phi (y.n) = 0
    yn=np.einsum('fqj,fj->fq',Y,h.equations[:,:3]);W=(ar[:,None]*yn/q)
    M=4*(W*g).sum()/(5*W.sum());phi=4*g-5*M
    for f,s in enumerate(h.simplices):
        for a in range(3): G[s[a]]+=ar[f]*(phi[f]*b[:,a]).mean()*h.equations[f,:3]
    return G,M
def merge(P,t):                    # drop vertices whose removal changes little volume
    while len(P)>4:
        V=ConvexHull(P).volume
        loss=[]
        for i in range(len(P)):
            loss.append(V-ConvexHull(np.delete(P,i,0)).volume)
        i=int(np.argmin(loss))
        if loss[i]<t*V: P=np.delete(P,i,0)
        else: break
    return P
if __name__=='__main__':
    nv,ns=int(sys.argv[1]),int(sys.argv[2])
    for st in range(ns):
        P=norm(rng.normal(size=(nv,3))) if st%2 else norm((lambda z:z/np.linalg.norm(z,axis=1)[:,None])(rng.normal(size=(nv,3))))
        n0=len(P);m0=S(P,500000)[0];hist=[]
        for it in range(600):
            G,M=grad(P);
            step=.15/max(np.abs(G).max(),.01)*(1 if it<400 else .3)
            P=norm(P+step*G);P=norm(merge(P,2e-3));hist.append(M)
            if len(P)==4: break
        m1,e=S(P,2000000)
        print(f'start v={n0} S={m0/MT:.4f}  end v={len(P)} it={it+1} S/S(tet)={m1/MT:.4f}+-{e/MT:.4f}',flush=True)
        if len(P)>4: print(np.round(P,3).tolist(),flush=True)
