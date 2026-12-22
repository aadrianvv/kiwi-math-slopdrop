import numpy as np, sys
from scipy.spatial import HalfspaceIntersection, ConvexHull
from scipy.optimize import minimize
def moments(V):
    # K={x:|Vx|<=1}
    n=V.shape[1]
    H=np.vstack([np.c_[V,-np.ones(len(V))],np.c_[-V,-np.ones(len(V))]])
    P=HalfspaceIntersection(H,np.zeros(n)).intersections
    P=np.unique(np.round(P,10),axis=0)
    h=ConvexHull(P,qhull_options='QJ' if n>3 else 'Qt')
    T=P[h.simplices]; d=np.abs(np.linalg.det(T))
    f=1.
    for i in range(2,n+1): f*=i
    vol=d.sum()/f
    s=T.sum(1)
    M=(np.einsum('k,kai,kaj->ij',d,T,T)+np.einsum('k,ki,kj->ij',d,s,s))/f/((n+1)*(n+2))
    return vol,M
def F(V):
    vol,M=moments(V); n=V.shape[1]
    return np.linalg.slogdet(M/vol)[1]-2*np.log(vol)
if __name__=="__main__":
    n,N,trials,seed=map(int,sys.argv[1:5]); rng=np.random.default_rng(seed)
    best=[]
    for t in range(trials):
        W0=rng.normal(size=(N-n,n))
        W0/=np.linalg.norm(W0,axis=1)[:,None]; W0*=rng.uniform(.6,1.3,size=(N-n,1))
        g=lambda w: -F(np.vstack([np.eye(n),w.reshape(N-n,n)]))-n*np.log(12)  # >=0 iff conj
        try: r=minimize(g,W0.ravel(),method='Nelder-Mead' if (N-n)*n<=6 else 'BFGS',options=dict(maxiter=1500 if (N-n)*n<=6 else 150))
        except Exception as e: print('err',e); continue
        W=r.x.reshape(N-n,n)
        # is it the cube?
        best.append(r.fun); print(t,g(W0.ravel()),r.fun,flush=True)
    print('min',min(best))
