"""Floating-point sanity tests (not part of the proof)."""
import numpy as np
from scipy.spatial import ConvexHull
rng=np.random.default_rng(1)
def J(zz,r):
    a=b=m1=m2=0; x,w=np.polynomial.legendre.leggauss(6)
    for i in range(len(zz)-1):
        L=zz[i+1]-zz[i]; t=(x+1)/2; z=zz[i]+L*t; s=r[i]+(r[i+1]-r[i])*t; W=w*L/2
        a+=(W*s**2).sum(); b+=(W*s**4).sum(); m1+=(W*s**2*z).sum(); m2+=(W*s**2*z*z).sum()
    v=m2/a-(m1/a)**2; return b*b*v/a**4
best=0
for _ in range(40000):                      # arbitrary concave profiles, not only monotone ones
    n=rng.integers(3,9); pts=np.c_[rng.random(n),rng.random(n)**rng.choice([.3,1,3])]
    pts=np.r_[pts,[[0,rng.random()*rng.integers(0,2)],[1,rng.random()*rng.integers(0,2)]]]
    o=np.argsort(pts[:,0]); h=[]
    for P in pts[o]:                        # upper hull
        while len(h)>1 and (h[-1][0]-h[-2][0])*(P[1]-h[-2][1])>=(h[-1][1]-h[-2][1])*(P[0]-h[-2][0]): h.pop()
        h.append(P)
    h=np.array(h); best=max(best,J(h[:,0],h[:,1]))
print("max J over random concave profiles %.6f  (bound %.6f, cone %.6f)"%(best,243/2000,J(np.array([0,1.]),np.array([1.,0]))))
def cov(P):
    H=ConvexHull(P); V=0; S=np.zeros((3,3))
    for t in H.simplices:
        T=P[t]; v=abs(np.linalg.det(T))/6; s=T.sum(0); V+=v; S+=v*(np.outer(s,s)+T.T@T)/20
    return V,S/V
wm=9; wL=0
cube=np.array([[i,j,k] for i in(-1,1) for j in(-1,1) for k in(-1,1)],float); octa=np.r_[np.eye(3),-np.eye(3)]
for it in range(3000):
    if it==0:P=cube
    elif it==1:P=octa
    else:
        n=rng.integers(3,12); P=rng.normal(size=(n,3)); 
        if it%2: P/=np.linalg.norm(P,axis=1)[:,None]
        P=np.r_[P,-P]
    V,C=cov(P); Q=P@np.linalg.inv(np.linalg.cholesky(C)).T; V=V/np.sqrt(np.linalg.det(C)); M=np.linalg.norm(Q,axis=1).max()
    wm=min(wm,V/(40*M/3)); wL=max(wL,1/V)
    if it<2: print("cube" if it==0 else "octahedron","|K| =%.4f, 40M/3 =%.4f"%(V,40*M/3))
print("min |K|/(40M/3) = %.5f (>= 1),  max L^3 = %.5f (<= 3/104 = %.5f)"%(wm,wL,3/104))
