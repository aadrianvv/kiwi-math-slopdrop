"""Independent referee checks for mazya44/PROOF.md.  A: exact symbolic. B: ratio of norms (floating). C: exact-arithmetic
matrices of Delta^{-1} grad div on q*P_k over an ellipsoid (an invariant space), eigenvalues printed in floating point."""
import sympy as sp, numpy as np, itertools
from fractions import Fraction as F
# ---- A1: for ARBITRARY smooth h, residual of u = x_n grad h with coefficient c: must be (2+c) grad d_n h modulo Delta h = 0
n=3; X=sp.symbols('x1:4'); c=sp.symbols('c'); h=sp.Function('h')(*X); Lh=sum(sp.diff(h,x,2) for x in X)
u=[X[-1]*sp.diff(h,x) for x in X]; dv=sum(sp.diff(u[i],X[i]) for i in range(n))
print('A1',[sp.simplify(sp.expand(sum(sp.diff(u[i],x,2) for x in X)+c*sp.diff(dv,X[i])-(2+c)*sp.diff(h,X[i],X[-1])
      -X[-1]*sp.diff(Lh,X[i])-c*sp.diff(X[-1]*Lh,X[i])).doit()) for i in range(n)])
# ---- A2: half-space model: u=(a+t d z)exp(i k.x'-|k|t); residual vanishes iff z.a=(1-2s)|k|d
t,k,s,d,a1,a2,x=sp.symbols('t k s d a1 a2 x',positive=True); z=(sp.I*k,-k); E=sp.exp(sp.I*k*x-k*t)
v=[(a+t*d*zz)*E for a,zz in zip((a1,a2),z)]; D=sp.diff(v[0],x)+sp.diff(v[1],t)
res=[sp.expand((s*(sp.diff(w,x,2)+sp.diff(w,t,2))-sp.diff(D,y))/E) for w,y in zip(v,(x,t))]
print('A2',[sp.simplify(r+zz*(z[0]*a1+z[1]*a2-(1-2*s)*k*d)) for r,zz in zip(res,z)])
# ---- B: ball |x-e_n|<1 touching 0, pole -s e_n
for n in (2,3,4):
    out=[]
    for s_ in (.1,.03,.01,.003):
        def U(P):
            y=P.copy(); y[:,-1]+=s_; r2=(y**2).sum(1); yn=y[:,-1]
            # Phi=|y|^{2-n} (or log): grad d_n Phi ∝ e_n r^-n - n y_n y r^{-n-2}
            G=-n*yn[:,None]*y*r2[:,None]**(-n/2-1); G[:,-1]+=r2**(-n/2); return np.abs(P[:,-1])*np.sqrt((G**2).sum(1))
        th=np.concatenate([[0],np.geomspace(1e-6,np.pi,40000)]); B=np.zeros((len(th),n)); B[:,0]=np.sin(th); B[:,-1]=1-np.cos(th)
        I=np.zeros((1,n)); I[0,-1]=s_
        out.append(round(float(U(I)[0]/U(B).max()*s_),4))
    print('B n=%d  s*|u(s e_n)|/max_bdry|u| :'%n,out)
# ---- C
def mons(n,K): return [e for e in itertools.product(range(K+1),repeat=n) if sum(e)<=K]
def der(p,i):
    r={}
    for e,c in p.items():
        if e[i]: f=list(e); f[i]-=1; r[tuple(f)]=r.get(tuple(f),0)+c*e[i]
    return r
def add(p,q):
    r=dict(p)
    for e,c in q.items(): r[e]=r.get(e,0)+c
    return r
def spec(ax2,K):       # semi-axes squared
    n=len(ax2); M=mons(n,K); ix={e:i for i,e in enumerate(M)}; N=len(M)
    Dl=np.zeros((N,N)); GD=np.zeros((n*N,n*N))
    for e in M:
        q={e:F(1)}
        for i in range(n): f=list(e); f[i]+=2; q[tuple(f)]=q.get(tuple(f),0)-F(1)/F(ax2[i])
        for i in range(n):
            di=der(q,i)
            for f,c in der(di,i).items(): Dl[ix[f],ix[e]]+=float(c)
            for j in range(n):
                for f,c in der(di,j).items(): GD[j*N+ix[f],i*N+ix[e]]+=float(c)
    w=np.linalg.eigvals(np.linalg.solve(np.kron(np.eye(n),Dl),GD)); assert abs(w.imag).max()<1e-5
    return np.sort(w.real)
def show(w):
    w=np.round(w,5); vals,c=np.unique(w[(w>1e-4)&(w<1-1e-4)],return_counts=True); return dict(zip(vals.tolist(),c.tolist()))
print('C ball n=3 K=3 (expect 1/3x3, 2/5x5, 3/7x7, 4/9x9):',show(spec((1,1,1),3)))
print('C disc n=2 K=4 (expect only 1/2):',show(spec((1,1),4)))
for t2 in (F(1,9),F(4),F(25),F(100)):
    w=spec((t2,1,1),4); m=w[(w>1e-4)&(w<1-1e-4)]
    print('C spheroid tau^2=%s: sigma_tau=%.5f present %s; min %.4f max %.4f; #(<.2)=%d'%(t2,float((1/t2)/(1/t2+2)),bool(abs(m-float((1/t2)/(1/t2+2))).min()<1e-6),m.min(),m.max(),(m<.2).sum()))
