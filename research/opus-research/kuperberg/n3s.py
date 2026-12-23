import numpy as np, sys
from scipy.spatial import ConvexHull
def wt(V):
    """dual points y_F and cone volumes of facets"""
    h=ConvexHull(V); eq=h.equations; n=V.shape[1]
    from math import factorial as F
    y=eq[:,:-1]/(-eq[:,-1:]); cv=np.abs(np.linalg.det(V[h.simplices]))/F(n)
    r=np.round(y,9)+0.; u,inv=np.unique(r,axis=0,return_inverse=True); inv=inv.ravel()
    c=np.bincount(inv,weights=cv); return u,c
def mom(V):
    V=np.vstack([V,-V]); n=V.shape[1]
    y,c=wt(V); x,d=wt(y); w=np.abs(x@y.T); m=d[:,None]*c[None,:]
    return m,w,m.sum(),n*n*(m*w).sum(),n*n*(m*w*w).sum()
if __name__=="__main__":
    from n3 import *
    rng=np.random.default_rng(1)
    def climb(f,m,n=3,its=2500):
        V=rng.normal(size=(m,n)); V/=np.linalg.norm(V,axis=1)[:,None]; b=f(V); s=.3
        for it in range(its):
            W=V+s*rng.normal(size=V.shape)*(rng.random((m,1))<.4)
            try: g_=f(W)
            except Exception: continue
            if g_>b: V,b=W,g_; s*=1.2
            else: s*=.985
            if s<1e-6: break
        return V,b
    for m in (4,5,6,7,8):
        for tr in range(3):
            V,b=climb(lambda V:mom(V)[3],m); print("S",m,b,"P",mom(V)[2],"T",mom(V)[4])
    for beta in (3,5,6,7,8,9):
        for m in (4,6,8,12):
            r=[climb(lambda V:(lambda q:q[4]+beta*q[2])(mom(V)),m) for _ in range(2)]
            print("T+bP",beta,"hanner",96+beta*32/3,m,max(q[1] for q in r))
