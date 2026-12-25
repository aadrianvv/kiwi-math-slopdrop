import numpy as np
from scipy.spatial import ConvexHull
def width_types(V,tol=1e-7):
    """returns dict type->min distance over facets of P-P, type=(#top,#bottom) sorted"""
    N,d=V.shape
    D=(V[:,None,:]-V[None,:,:]).reshape(-1,d)
    D=D[np.any(np.abs(D)>1e-9,axis=1)]
    # dedupe
    D=D[np.unique(np.round(D,9),axis=0,return_index=True)[1]]
    h=ConvexHull(D)
    eq=h.equations; dist=-eq[:,-1]; U=eq[:,:-1]
    key=np.unique(np.round(np.c_[U],6),axis=0,return_index=True)[1]
    U=U[key];dist=dist[key]
    S=V@U.T
    top=(S>S.max(0)-tol).sum(0); bot=(S<S.min(0)+tol).sum(0)
    return U,dist,top,bot
def score(V):
    """min nonVF / min VF ; >1 means width attained at vertex-facet"""
    U,dist,top,bot=width_types(V)
    lo=np.minimum(top,bot); 
    vf=lo==1
    if not vf.any(): return 0,None
    a=dist[vf].min(); b=dist[~vf].min() if (~vf).any() else 9e9
    return b/a,a
