#!/usr/bin/env python3
"""Referee's own floating-point test of Theorems 1 and 3 on smooth bodies given by support functions H:
y(u) = grad H(u) is the boundary point with outward unit normal u.  Sampling is dense near the farthest point y0
(scales 10^-1 ... 10^-6).  Prints the largest delta = 10^-k that works for each body, and control failures."""
import numpy as np
rng=np.random.default_rng(11)
def poly(V,p,r,c):
    def g(U):
        t=np.maximum(U@V.T,0); s=(t**p).sum(1)**(1/p); return ((t/s[:,None])**(p-1))@V+r*U+c
    return g
def ell(A,c):
    def g(U): W=U@A.T; return (W/np.linalg.norm(W,axis=1)[:,None])@A+c
    return g
def cw(n,a,c):      # constant width 2: H = |u| + a*T(u)/|u|^2 + c.u,  T an odd cubic
    def g(U):
        x=U[:,0];y=U[:,1];z=U[:,2] if n==3 else 0*x
        T=x**3-3*x*y*y+z**3; G=np.c_[3*x*x-3*y*y,-6*x*y,3*z*z][:,:n]
        return U+a*(G-2*T[:,None]*U)+c
    return g
def body_ok(g,n):
    u=rng.normal(size=(20000,n)); u/=np.linalg.norm(u,axis=1)[:,None]; y=g(u)
    return ((y*u).sum(1)>1e-3).all() and all(((y-y[i])@u[i]<1e-9).all() for i in range(200))
def samples(g,n):
    u=rng.normal(size=(60000,n)); u/=np.linalg.norm(u,axis=1)[:,None]
    y=g(u); u0=y[np.linalg.norm(y,axis=1).argmax()][None]
    for _ in range(20000):
        u0=u0/np.linalg.norm(u0); w=g(u0)
        if np.linalg.norm(w/np.linalg.norm(w)-u0)<1e-15: break
        u0=w
    u0=u0/np.linalg.norm(u0); L=[u]
    for sg in (1,-1):
        for k in range(1,7): L.append(sg*u0+10.0**-k*rng.normal(size=(20000,n))*np.exp(rng.normal(size=(20000,n))))
    U=np.vstack(L); U/=np.linalg.norm(U,axis=1)[:,None]; return g(U),U,u0[0]
def hits(y,U,X): return np.minimum(y@X.T,U@X.T).max(1).min()
def first(y,U,mk):
    for k in range(0,8):
        if hits(y,U,mk(10.0**-k))>0: return k
    return None
def basis(e1,rest=None):
    n=len(e1); M=np.c_[e1,rng.normal(size=(n,n-1)) if rest is None else rest]; Q=np.linalg.qr(M)[0]
    Q[:,0]*=np.sign(Q[:,0]@e1); return Q.T
print("Theorem 1: exponent k of a working delta = 10^-k (None = failure)")
for n in (2,3):
    R=lambda: np.linalg.qr(rng.normal(size=(n,n)))[0]
    B=[]
    for t in range(4):
        ax=np.exp(rng.uniform(-1.5,1.5,n)); A=np.diag(ax)@R(); d=rng.normal(size=n); d*=.85/np.linalg.norm(d)
        B.append((f"ellipsoid off-centre {t}",ell(A,d@A)))
    B.append(("thin ellipsoid",ell(np.diag([1]*(n-1)+[.02]),np.r_[.8,[0]*(n-1)])))
    for t in range(3):
        while True:
            V=rng.normal(size=(3*n,n)); g=poly(V,12,.05,0)
            if body_ok(g,n): break
        B.append((f"rounded polytope {t}",g))
    B.append(("constant width",cw(n,.1,np.r_[.3,.4,[0]*(n-2)][:n]))); B.append(("constant width centred",cw(n,.1,0)))
    for nm,g in B:
        assert body_ok(g,n),nm
        y,U,u0=samples(g,n); E=basis(u0)
        X=lambda d,s=1: np.array([-E[0]]+[e*E[i]+s*d*E[0] for i in range(1,n) for e in (1,-1)])
        print(f" n={n} {nm:24s} k={first(y,U,X)}   control (-delta): {first(y,U,lambda d:X(d,-1))}")
print("Theorem 3 (n=3, O-symmetric, C^2): 4 vectors")
n=3
S=[("ellipsoid",ell(np.diag([1,.8,.3]),0)),("near-spherical",ell(np.diag([1,.99,.98]),0)),("thin",ell(np.diag([1,.9,.02]),0))]
for t in range(3):
    V=rng.normal(size=(5,3)); S.append((f"rounded symm. polytope {t}",poly(np.r_[V,-V],12,.05,0)))
for nm,g in S:
    assert body_ok(g,n),nm
    y,U,u0=samples(g,n); E=basis(u0); T=E[1:]
    h=1e-5; J=np.array([(g((u0+h*t)[None]/np.sqrt(1+h*h))[0]-g((u0-h*t)[None]/np.sqrt(1+h*h))[0])/(2*h) for t in T])@T.T
    W=np.linalg.eigh((J+J.T)/2)[1].T@T          # principal directions at y0
    mk=lambda W: (lambda d: np.array([W[0]+d*u0,-W[0]+d*u0,W[1]-d*u0,-W[1]-d*u0]))
    a=.6; Wr=np.array([np.cos(a)*W[0]+np.sin(a)*W[1],-np.sin(a)*W[0]+np.cos(a)*W[1]])
    ks=[first(y,U,mk(W)),first(y,U,mk(W[::-1]))]
    d=10.0**-5
    print(f" {nm:26s} k={ks}  at delta=1e-5: principal basis {hits(y,U,mk(W)(d)):.1e}, rotated basis {hits(y,U,mk(Wr)(d)):.1e}, delta=0 {hits(y,U,mk(W)(0)):.1e}")
