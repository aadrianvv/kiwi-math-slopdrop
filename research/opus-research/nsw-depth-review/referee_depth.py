"""Independent floating-point test of Claims 1-2 (referee). Works directly in x-space (no use of the lift's marginals).
P has density ~ g^-(d+a), g = max of affine functions on a (possibly unbounded) convex domain, s=-1/a.
x0 (the point used in the proof) in x-space: x0 = int x (g+lam)^-(d+2) / int (g+lam)^-(d+2), where lam=0 for a=1 and, for a<1,
lam solves lam*(d+1)*int (g+lam)^-(d+2) = (1-a)*int (g+lam)^-(d+1)."""
import numpy as np, math, sys
from scipy.optimize import minimize
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
kap=lambda a:(a/math.e)**a/math.gamma(a)
GX,GW=np.polynomial.legendre.leggauss(16); GX=(GX+1)/2; GW=GW/2
# ---------- d=2, polar coordinates round c ----------
def setN(N):
    global NT,TH,E
    NT=N; TH=(np.arange(NT)+.5)*2*math.pi/NT; E=np.c_[np.cos(TH),np.sin(TH)]
setN(360)
def whiten(par,c,rep=4):
    # affine change of variables (Pi is affine invariant) making the g^-6 weight round, and recentring at its mean
    for _ in range(rep):
        a,b,n,h=par; w=[radial(par,c,6,k) for k in (1,2,3)]
        if w[0] is None: return None
        M=w[0].sum(); mu=(w[1][:,None]*E).sum(0)/M; S=(w[2][:,None,None]*E[:,:,None]*E[:,None,:]).sum(0)/M-np.outer(mu,mu)
        try: L=np.linalg.cholesky(S)
        except np.linalg.LinAlgError: return None
        c=c+mu; par=(a+b@c,b@L,n@L,h-n@c); c=np.zeros(2)
        if len(h) and par[3].min()<=0: return None
    return par,c
def radial(par,c,p,k,lam=0.):
    """int_0^rmax r^k (g(c+r e)+lam)^-p dr for each direction"""
    a,b,n,h=par; A=(a+b@c+lam)[:,None]+0*TH; B=b@E.T; m=len(a)
    if len(h):
        num=(h-n@c)[:,None]; den=n@E.T
        if num.min()<=0: return None
        rmax=np.where(den>1e-14,num/np.maximum(den,1e-14),np.inf).min(0)
    else: rmax=np.full(NT,np.inf)
    bp=[np.zeros(NT)]
    for i in range(m):
        for j in range(i):
            with np.errstate(all='ignore'): r=(A[j]-A[i])/(B[i]-B[j])
            bp.append(np.where(np.isfinite(r)&(r>0)&(r<rmax),r,0.))
    bp=np.sort(np.array(bp),0); out=np.zeros(NT); J=np.arange(NT)
    def seg(r0,r1):
        rm=(r0+r1)/2; i=(A+B*rm).argmax(0); al,be=A[i,J],B[i,J]
        u0=al+be*r0; u1=al+be*r1; big=np.abs(u1-u0)>.1*np.minimum(u0,u1)
        s=0.
        for x,w in zip(GX,GW):
            r=r0+(r1-r0)*x; f=w*(r1-r0)*r**k*(al+be*r)**-p
            v=u0*(u1/u0)**x; bb=np.where(big,be,1.); rr=(v-al)/bb
            f2=w*np.log(u1/u0)*v/bb*rr**k*v**-p
            s=s+np.where(big,f2,f)
        return s
    for q in range(len(bp)-1): out+=seg(bp[q],bp[q+1])
    r0=bp[-1]; fin=np.isfinite(rmax)
    if fin.any(): out+=np.where(fin,seg(r0,np.where(fin,rmax,r0+1)),0)
    if (~fin).any():
        i=(A+B*(2*r0+1)).argmax(0); i=(A+B*1e9).argmax(0); al,be=A[i,J],B[i,J]
        if be[~fin].min()<=1e-6: return None
        u=al+be*r0; t=0
        for l in range(k+1): t=t+math.comb(k,l)*(-al)**(k-l)*u**(l+1-p)/(p-l-1)
        out+=np.where(fin,0,t/be**(k+1))
    return out
def depth2(par,c,al):
    rho=radial(par,c,2+al,1)
    if rho is None or not np.isfinite(rho).all(): return -1
    cs=np.r_[0,np.cumsum(np.r_[rho,rho])]; return (cs[NT//2:NT//2+NT]-cs[:NT]).min()/rho.sum()
def x0_2(par,al,c):
    I=lambda p,k,l:radial(par,c,p,k,l)
    if I(2+al,1,0.) is None: return None
    lam=0.
    if al<1:
        f=lambda l:l*3*I(4,1,l).sum()/I(3,1,l).sum()-(1-al)
        lo,hi=-12,12
        for _ in range(50):
            m=(lo+hi)/2
            if f(10**m)<0: lo=m
            else: hi=m
        lam=10**lo
    q=I(4,2,lam); return c+(q[:,None]*E).sum(0)/I(4,1,lam).sum()
def valid(par):
    a,b,n,h=par; return (a+0).max()>0
def norm(par):  # shift so that g>=1 at the minimum: LP
    from scipy.optimize import linprog
    a,b,n,h=par; m=len(a)
    r=linprog([0,0,1],A_ub=np.r_[np.c_[b,-np.ones(m)],np.c_[n,np.zeros(len(h))]] if len(h) else np.c_[b,-np.ones(m)],b_ub=np.r_[-a,h],bounds=[(None,None)]*3)
    if r.status!=0: return None
    return (a-r.x[2]+par_eps,b,n,h),r.x[:2]
par_eps=1.
def evalpar(par,al,full):
    q=norm(par)
    if q is None: return None
    par,c=q
    # strictly interior start: average with small steps
    if len(par[3]):
        from scipy.optimize import linprog
        n,h=par[2],par[3]; r=linprog([0,0,-1],A_ub=np.c_[n,np.linalg.norm(n,axis=1)],b_ub=h,bounds=[(None,None)]*2+[(0,1)])
        if r.status!=0 or r.x[2]<1e-6: return None
        c=.9*c+.1*r.x[:2]
    q=whiten(par,c)
    if q is None: return None
    par,c=q; x0=x0_2(par,al,c)
    if x0 is None or not np.isfinite(x0).all(): return None
    d0=depth2(par,x0,al)
    # grid check: the same quantity on a 4 times finer grid of directions must agree
    setN(1440); x1=x0_2(par,al,c); d1=depth2(par,x1,al) if x1 is not None else -1; setN(360)
    if abs(d1-d0)>.003: return None
    if not full: return d1,None
    r=minimize(lambda z:-depth2(par,z,al),x0,method='Nelder-Mead',options=dict(xatol=1e-4,fatol=1e-6,maxiter=200))
    return d0,max(d0,-r.fun)
def search(al,full,restarts,iters):
    best=9;bp=None
    for r in range(restarts):
        m=rng.integers(1,5); nh=rng.integers(0,4)
        par=[rng.normal(size=m),rng.normal(size=(m,2))*3,rng.normal(size=(nh,2)),np.abs(rng.normal(size=nh))+.2]
        v=evalpar(par,al,full)
        if v is None: continue
        o=v[1] if full else v[0]; st=.7
        for it in range(iters):
            q=[x+st*rng.normal(size=x.shape)*(rng.random(x.shape)<.5) for x in par]; w=evalpar(q,al,full)
            if w is None: continue
            ow=w[1] if full else w[0]
            if 0<ow<o: par,o=q,ow
            else: st=max(st*.96,.03)
        if 0<o<best: best=o;bp=par
    return best
if __name__=='__main__':
    # self-test: uniform-like (projective image of a triangle) and Cauchy-type
    tri=(np.array([1.]),np.array([[0.,0.]]),np.array([[-1.,0],[0,-1.],[1,1.]]),np.array([0,0,1.]))
    print("triangle uniform: depth at centroid %.5f (4/9=%.5f)"%(depth2(tri,np.array([1/3,1/3]),1.),4/9))
    tri2=(np.array([1.]),np.array([[5.,1.]]),tri[2],tri[3]); x=x0_2(tri2,1.,np.array([.2,.2]))
    print("projective image of the triangle, s=-1: depth at x0 %.5f"%depth2(tri2,x,1.))
    print("bounds: s=-1,d=2: 1/e=%.4f, ((d+1)/(d+2))^(d+1)=%.4f, 1/(d+1)=.3333"%(1/math.e,(3/4)**3))
    for al in ([float(x) for x in sys.argv[2:]] or (1.,.8,.5,.2)):
        a=search(al,False,10,100); b=search(al,True,4,35)
        print(f"d=2 a={al} s={-1/al:.2f}: min depth at x0 found {a:.4f}; min over measures of max depth found {b:.4f}; kappa={kap(al):.4f}",flush=True)
