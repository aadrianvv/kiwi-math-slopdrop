# independent optimiser. (a) LP in EDGE LENGTHS (inner approx) for fixed contact normals; (b) vertex SLSQP
import numpy as np, sys, time
from scipy.optimize import linprog, minimize, brentq
f=lambda x:x-np.sin(x)
rho=lambda b:b/2*np.sqrt((2-b)/(2+b))
S=lambda r:2*np.sqrt(1-4*r*r)+2*np.arcsin(2*r)
Iso=lambda r:2+brentq(lambda b:rho(b)-r,1e-12,1)
C=lambda r:np.pi-6*f(np.arccos(min(1,r+3**-.5)))
q=3**.5/6
U=lambda r:max(S(r),Iso(r)) if r<=q else C(r)
if __name__=="__main__":
    rs=brentq(lambda r:S(r)-Iso(r),.2,q-1e-9); print("r*",rs,S(rs),"at sqrt3/6: S,I,C",S(q),Iso(q-1e-15),C(q),"C(1-1/sqrt3)",C(1-3**-.5))
def lp(r,ph,N):
    # vertices from edges with normals th_j; includes contact normals exactly
    th=np.r_[2*np.pi*np.arange(N)/N,ph]; th=np.unique(np.mod(th,2*np.pi)); th=np.unique(np.r_[th,np.mod(th+np.pi,2*np.pi)].round(13))
    M=len(th); e=np.c_[-np.sin(th),np.cos(th)]
    # vertex k (after edge k) = x0+sum_{j<=k} l_j e_j ; vars l(M),x0(2); h(th_k)=n_k.v_k
    n=np.c_[np.cos(th),np.sin(th)]
    L=np.tril(np.ones((M,M)))
    H=np.zeros((M,M+2)); H[:,:M]=L*(n@e.T); H[:,M:]=n
    H2=M//2
    Aub=[H[k]+H[k+H2] for k in range(H2)]; b=[1]*H2
    for p in ph:
        k=int(np.argmin(np.abs(np.angle(np.exp(1j*(th-p)))))); Aub.append(H[k]); b.append(r)
    Aeq=np.zeros((2,M+2)); Aeq[:,:M]=e.T
    R=linprog(-np.r_[np.ones(M),0,0],A_ub=np.array(Aub),b_ub=b,A_eq=Aeq,b_eq=[0,0],bounds=[(0,None)]*M+[(None,None)]*2,method='highs')
    if R.fun is None: return -1,None
    l=R.x[:M]; v=R.x[M:]+np.cumsum(l[:,None]*e,0)
    D=np.sqrt(((v[:,None]-v[None])**2).sum(-1)).max()
    # rigorous competitor: scale to D=1 -> inradius <= r/D (<=r), U increasing, so p/D<=U(r/D) is required
    return -R.fun/D,(D,v)
def tri(r,A,B,N):
    if min(A,B,np.pi-A-B)<.01: return -9
    p,(D,v)=lp(r,[0,np.pi-A,2*np.pi-A-B],N); return p-U(min(.5,r/D))
def _old(r,A,B,N):
    if min(A,B,np.pi-A-B)<.01: return -1
    return lp(r,[0,np.pi-A,2*np.pi-A-B],N)[0]
if __name__=="__main__":
    t0=time.time()
    for r in [.06,.15,.22,.255,.2637,.272,.284,.292,.305,.33,.36,.40,.42,.45]:
        if r<q or True:
            L=sorted(((tri(r,A,B,36),A,B) for A in np.linspace(.06,1.047,9) for B in np.linspace(A,(np.pi-A)/2,7)),reverse=True)
        best=(-9,)
        for s0 in (L[0],L[3]):
            R=minimize(lambda x:-tri(r,x[0],x[1],72),s0[1:],method='Nelder-Mead',options=dict(maxiter=45,initial_simplex=np.array([s0[1:],np.add(s0[1:],(.04,.01)),np.add(s0[1:],(.01,-.04))])))
            best=max(best,(tri(r,*R.x,180),*R.x))
        st=lp(r,[0,np.pi],180)[0]
        print("r=%.4f tri-U %+.3e (angles %.3f %.3f) strip-U %+.3e U %.6f  t=%.0f"%(r,best[0],best[1],best[2],st-U(r),U(r),time.time()-t0),flush=True)
