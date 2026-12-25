# vertex optimiser: n vertices + three contact normals free; D<=1; K in the tangent triangle of inradius r => inradius<=r
import numpy as np, sys, time
from scipy.optimize import minimize
from opt import U,S
rng=np.random.default_rng(5)
def solve(r,n,seedshape):
    pa=np.array([(i,j) for i in range(n) for j in range(i+1,n)]); I,J=pa.T; m=len(pa)
    nx=np.roll(np.arange(n),-1)
    def un(z): return z[:2*n].reshape(n,2),z[2*n:]
    def obj(z):
        x,_=un(z); d=x[nx]-x; L=np.sqrt((d**2).sum(1)+1e-16); u=d/L[:,None]; g=np.zeros(2*n+3); G=-u; G=G+u[(np.arange(n)-1)%n]; g[:2*n]=G.ravel(); return -L.sum(),-g
    def con(z):
        x,p=un(z); d=x[I]-x[J]; N=np.c_[np.cos(p),np.sin(p)]
        gap=[np.sin(p[1]-p[0]),np.sin(p[2]-p[1]),np.sin(p[0]-p[2])]   # >=0: normals positively span 0
        return np.r_[1-(d**2).sum(1),(r-x@N.T).ravel(),gap]
    def jac(z):
        x,p=un(z); d=x[I]-x[J]; k=np.arange(m); A=np.zeros((m+3*n+3,2*n+3))
        for c in (0,1): A[k,2*I+c]=-2*d[:,c]; A[k,2*J+c]=2*d[:,c]
        N=np.c_[np.cos(p),np.sin(p)]; T=np.c_[-np.sin(p),np.cos(p)]
        for i in range(n):
            for q in range(3):
                A[m+3*i+q,2*i:2*i+2]=-N[q]; A[m+3*i+q,2*n+q]=-x[i]@T[q]
        o=m+3*n
        for q,(a,b) in enumerate(((0,1),(1,2),(2,0))): c=np.cos(p[b]-p[a]); A[o+q,2*n+b]=c; A[o+q,2*n+a]=-c
        return A
    th=np.sort(rng.uniform(0,2*np.pi,n)); x0=np.c_[np.cos(th),np.sin(th)]*r*rng.uniform(.8,1.4)*np.array([1,rng.uniform(.6,1)])
    p0=np.array([0,2*np.pi/3,4*np.pi/3])+rng.uniform(-.5,.5,3) if seedshape else np.array([np.pi/2,np.pi/2+np.pi-.1,3*np.pi/2+.1])+rng.uniform(-.08,.08,3)
    R=minimize(obj,np.r_[x0.ravel(),p0],jac=True,constraints=dict(type='ineq',fun=con,jac=jac),method='SLSQP',options=dict(maxiter=150,ftol=1e-10))
    x,_=un(R.x); viol=max(0,-con(R.x).min()); 
    from scipy.spatial import ConvexHull
    h=ConvexHull(x); return h.area,viol
t0=time.time(); n=int(sys.argv[1]); K=int(sys.argv[2])
for r in [.1,.2,.255,.2637,.272,.284,.295,.32,.38,.44]:
    res=[solve(r,n,s%2) for s in range(K)]; ok=[p for p,v in res if v<1e-7]
    print("r=%.4f best %.6f U %.6f diff %+.2e  strip %.6f  (%d/%d feasible) t=%.0f"%(r,max(ok) if ok else -1,U(r),(max(ok) if ok else -9)-U(r),S(r),len(ok),K,time.time()-t0),flush=True)
