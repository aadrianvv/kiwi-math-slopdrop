"""Independent tests of Section 3 of ../meyer/PROOF.md.  T1 is exact symbolic; T2-T5 are floating point.
Shares no code with ../meyer/check.py.  Quadrature: K is split into cones over boundary simplices, each
integrated by a Gauss-Legendre rule in Duffy coordinates (the integrands are rational and bounded on int K)."""
import itertools, numpy as np, sympy as sp
from scipy.spatial import HalfspaceIntersection, ConvexHull
from scipy.optimize import minimize
rng=np.random.default_rng(20261222)

# ---------- T1: identity (3) for GENERIC functions Y, Phi (nothing special about H is used)
def T1(n):
    x=sp.symbols('x1:%d'%(n+1)); d=sp.Symbol('delta')
    Y=sp.Matrix([sp.Function('Y%d'%i)(*x) for i in range(n)]); F=sp.Function('Phi')(*x)
    g=[sp.diff(F,t) for t in x]; J=Y.jacobian(x)
    L=J.trace()-d*sum(a*b for a,b in zip(g,Y)); U=J*Y-L*Y
    lhs=sum(sp.diff(U[k],x[k])-d*g[k]*U[k] for k in range(n))         # = e^{d Phi} div(e^{-d Phi} U)
    rhs=(J*J).trace()+d*(Y.T*sp.hessian(F,x)*Y)[0]-L**2
    return sp.expand(lhs-rhs)==0
print("T1 identity (3), generic Y and Phi, n=2,3:",T1(2),T1(3))

# ---------- quadrature on K={|<x,w_j>|<=1}
def simplices(W):
    n=W.shape[1]; M=np.linalg.cholesky(np.linalg.inv(W.T@W))          # precondition: x=M y
    A=W@M; A2=np.vstack([A,-A]); P=HalfspaceIntersection(np.hstack([A2,-np.ones((len(A2),1))]),np.zeros(n)).intersections
    P=np.unique(np.round(P,12),axis=0); h=ConvexHull(P); return P[h.simplices]@M.T
def rule(n,m):                                                      # Duffy: r^(n-1) dr times uniform measure on a simplex
    from scipy.special import roots_jacobi
    ax=[]
    for i in range(n):                                              # weight r^(n-1) for i=0, (1-s)^(n-1-i) for i>=1
        z,c=roots_jacobi(m,0,n-1) if i==0 else roots_jacobi(m,n-1-i,0); ax.append(((z+1)/2,c/c.sum()))
    G=np.array(list(itertools.product(*[a[0] for a in ax]))); c=np.prod(np.array(list(itertools.product(*[a[1] for a in ax]))),axis=1)
    bar=np.zeros((len(G),n)); left=np.ones(len(G))
    for i in range(1,n): bar[:,i-1]=left*G[:,i]; left=left*(1-G[:,i])
    bar[:,n-1]=left
    return G[:,:1]*bar,c
def nodes(W,m):
    S=simplices(W); B,c=rule(W.shape[1],m)
    X=np.concatenate([B@s for s in S]); w=np.concatenate([c*abs(np.linalg.det(s)) for s in S]); return X,w/w.sum()
def fields(W,X,v):
    n=W.shape[1]; s=np.clip(X@W.T,-1+1e-15,1-1e-15); e=1-s*s
    b=e**-3; db=6*s*e**-4
    H=np.eye(n)+np.einsum('kj,ja,jb->kab',b,W,W); HI=np.linalg.inv(H); Y=HI@v
    DY=-np.einsum('kj,kja,jb->kab',db*(Y@W.T),np.einsum('kab,jb->kja',HI,W),W)
    return s,b,HI,Y,DY
def ratio(W,v,m):
    X,w=nodes(W,m); Y=fields(W,X,v)[3]
    return 36*(w@(X@v)**2)/(w@(Y@v))
unit=lambda z: z/np.linalg.norm(z)

# ---------- T2: formula for DY, pointwise trace bound, Schur-square bound
e1=e2=0; e3=-9; e4=-9
for _ in range(300):
    n=int(rng.integers(2,5)); N=int(rng.integers(n,n+6)); W=rng.normal(size=(N,n))*np.exp(1.5*rng.normal(size=(N,1))); v=unit(rng.normal(size=n))
    D=rng.normal(size=n); x=D/np.max(abs(W@D))*rng.choice([.3,.9,.99]); 
    s,b,HI,Y,DY=[a[0] for a in fields(W,x[None],v)]
    A=np.sqrt(b)[:,None]*W; P=A@HI@A.T; r=6*s/(1-s*s)*(W@Y); t=np.trace(DY@DY)
    e2=max(e2,abs(t-r@(P*P)@r)/(abs(t)+r@r)); e3=max(e3,np.linalg.eigvalsh(P*P)[-1]); e4=max(e4,t/(36*(v@Y)))
# DY formula checked in 80-digit arithmetic (double precision loses digits when some |w_j| are large and x is near a facet)
import mpmath as mp; mp.mp.dps=80
for _ in range(60):
    n=int(rng.integers(2,5)); N=int(rng.integers(n,n+6)); W=rng.normal(size=(N,n))*np.exp(1.5*rng.normal(size=(N,1))); v=mp.matrix(unit(rng.normal(size=n)))
    D=rng.normal(size=n); x=mp.matrix(D/np.max(abs(W@D))*rng.choice([.3,.9,.99])); Wm=mp.matrix(W.tolist())
    def Hi(z):
        t=Wm*z; return (mp.eye(n)+Wm.T*mp.diag([(1-a*a)**-3 for a in t])*Wm)**-1
    HI=Hi(x); Y=HI*v; t=Wm*x; wy=Wm*Y; DY=-(HI*Wm.T)*mp.diag([6*a*(1-a*a)**-4*c for a,c in zip(t,wy)])*Wm
    num=mp.matrix(n,n); h=mp.mpf(10)**-30
    for k in range(n):
        e=mp.zeros(n,1); e[k]=h; dY=(Hi(x+e)*v-Hi(x-e)*v)/(2*h)
        for i in range(n): num[i,k]=dY[i]
    e1=max(e1,float(mp.norm(num-DY)/mp.norm(DY)))
print("T2 rel. error of DY formula %.1e; of trace formula %.1e; max eig of (P_jl^2) %.6f (<=1); max tr/(36<v,Y>) %.4f (<=1)"%(e1,e2,e3,e4))

# ---------- T3: boundary terms vanish: at delta=0, int<v,Y>=-int<x,v>divY and int(divY)^2=int tr((DY)^2)
def T3(W,v,m):
    X,w=nodes(W,m); _,_,_,Y,DY=fields(W,X,v); dv=np.trace(DY,axis1=1,axis2=2); tr=np.einsum('kab,kba->k',DY,DY)
    a,b=w@(Y@v),-(w@((X@v)*dv)); c,d=w@dv**2,w@tr; return abs(a-b)/abs(a),abs(c-d)/abs(c)
print("T3 relative errors of the two integrated identities at delta=0:")
for name,W,m in [("random hexagon",rng.normal(size=(3,2)),80),("random 5 strips n=2",rng.normal(size=(5,2)),80),
                 ("n=3, 5 strips",rng.normal(size=(5,3)),28)]:
    print("   %-22s %.1e %.1e"%((name,)+T3(W,unit(np.arange(1,W.shape[1]+1.)),m)))

# ---------- T4: inequality (4), ratio = 36 Var<X,v>/q >= 1 on bodies chosen to be bad
def worst(W,m):
    n=W.shape[1]; V=[unit(z) for z in rng.normal(size=(6,n))]+list(np.eye(n))+list(np.linalg.svd(W)[2])
    X,w=nodes(W,m); HI=fields(W,X,V[0])[2]; C=(X*w[:,None]).T@X; Q=np.einsum('k,kab->ab',w,HI)
    from scipy.linalg import eigh                                     # exact minimum over v of v'Cv/v'Qv
    return 36*eigh(C,Q,eigvals_only=True)[0]
rot=lambda t: np.array([[np.cos(t),np.sin(t)],[-np.sin(t),np.cos(t)]])
fam=[]
for a in (1e-3,1e-1,1,10,1e3): fam.append(("square, widths 1 and 1/%g"%a,np.diag([1,a])@rot(.3),60))
for eps in (1e-1,1e-2,1e-3): fam.append(("4 nearly parallel strips, eps=%g"%eps,np.column_stack([np.ones(4),eps*np.array([-1,-.3,.4,1])]),60))
for eps in (1e-2,1e-3): fam.append(("near-duplicate strips on a square, eps=%g"%eps,np.array([[1,0],[0,1],[1,eps],[eps,1]]),60))
k=np.arange(12)*np.pi/12; fam.append(("regular 24-gon",np.column_stack([np.cos(k),np.sin(k)]),30)); fam.append(("regular 24-gon, normals x30",30*np.column_stack([np.cos(k),np.sin(k)]),30))
for n in (3,4):
    sg=np.array([(1,)+t for t in itertools.product([1,-1],repeat=n-1)],float); m={3:20,4:9}[n]
    fam+= [("cube n=%d"%n,np.eye(n),m),("cube n=%d, normals x100"%n,100*np.eye(n),m),("cross-polytope n=%d"%n,sg,m),("cross-polytope/sqrt n, n=%d"%n,sg/np.sqrt(n),m),
           ("slab-like box n=%d"%n,np.diag([100]+[.1]*(n-1)),m),("cube cut by 1.0x(1,..,1)/sqrt n, n=%d"%n,np.vstack([np.eye(n),np.ones(n)/np.sqrt(n)]),m),
           ("thin cross-polytope n=%d"%n,sg*np.array([50]+[1]*(n-1)),m)]
print("T4 minimum over v of 36 Var/q (must be >= 1):"); mn=9e9
for name,W,m in fam:
    a,b=worst(W,m),worst(W,m-(4 if m>10 else 1)); mn=min(mn,a); print("   %-46s %9.4f  (coarser rule %9.4f)"%(name,a,b))
r=[]
for _ in range(400):
    n=int(rng.choice([2,2,2,3])); N=int(rng.integers(n,n+6)); W=rng.normal(size=(N,n))*np.exp(2*rng.normal(size=(N,1)))
    if np.linalg.cond(W)>1e4: continue
    try: r.append(worst(W,{2:30,3:12}[n]))
    except Exception: pass
print("   %d random bodies n=2,3: min %.4f"%(len(r),min(r)))
# ---------- T5: direct minimisation of the ratio over W (n=2)
best=9e9
for N in (2,3,4):
    for _ in range(4):
        def f(z):
            W=z.reshape(N,2)
            if np.linalg.cond(W)>1e4 or abs(z).max()>1e3: return 1e3
            try: return worst(W,20)
            except Exception: return 1e3
        o=minimize(f,rng.normal(size=2*N)*np.exp(rng.normal()),method='Nelder-Mead',options=dict(maxiter=400)); best=min(best,o.fun)
print("T5 smallest ratio found by Nelder-Mead, n=2, N=2..4: %.4f ; 1-D wide-normal limit 36*(1/3)/(16/35)=26.25"%best)
