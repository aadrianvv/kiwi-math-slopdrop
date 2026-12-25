import numpy as np, scipy.sparse as sp, sys, time
from scipy.optimize import linprog
from scipy.spatial import ConvexHull
rng=np.random.default_rng(int(sys.argv[2]) if len(sys.argv)>2 else 0)
D=[(1,0),(0,1),(1,1),(1,-1),(2,1),(1,2),(2,-1),(1,-2),(3,1),(1,3),(3,-1),(1,-3)]
def solve(inK,R,U):
    # mu in [0,1] on K pts, [-1,0] outside; zero line sums; max sum over K
    n=2*R+1; xs,ys=np.meshgrid(np.arange(-R,R+1),np.arange(-R,R+1)); xs=xs.ravel(); ys=ys.ravel()
    N=len(xs); rows=[];cols=[];r0=0
    for (a,b) in U:
        v=b*xs-a*ys; u,inv=np.unique(v,return_inverse=True)
        rows.append(inv+r0); cols.append(np.arange(N)); r0+=len(u)
    A=sp.csr_matrix((np.ones(N*len(U)),(np.concatenate(rows),np.concatenate(cols))),shape=(r0,N))
    k=inK(xs,ys)
    bounds=[(0,1) if t else (-1,0) for t in k]
    res=linprog(-k.astype(float),A_eq=A,b_eq=np.zeros(r0),bounds=bounds,method='highs')
    return -res.fun, k.sum()
def poly(P):
    h=ConvexHull(P).equations
    return lambda x,y: np.all(h[:,0:1]*x+h[:,1:2]*y+h[:,2:3]<=1e-9,axis=0)
if __name__=="__main__":
    R=14
    for m in range(4,9):
        U=D[:m]; best=0; t=time.time(); cnt=0; hits=0
        while time.time()-t<60:
            nv=rng.integers(3,14); rad=rng.integers(3,9)
            if rng.random()<0.5:
                P=rng.integers(-rad,rad+1,size=(nv,2))
            else:
                th=np.sort(rng.random(nv))*2*np.pi; P=np.rint(rad*np.c_[np.cos(th),np.sin(th)])
            if rng.random()<0.5: P=np.r_[P,-P]
            try: f=poly(P)
            except Exception: continue
            v,s=solve(f,R,U); cnt+=1
            if v>1e-6: hits+=1
            if v>best: best=v; B=P[ConvexHull(P).vertices].tolist(); bs=s
        print(m,U,'trials',cnt,'nonunique',hits,'best',best,(B,bs) if best>0 else None,flush=True)
