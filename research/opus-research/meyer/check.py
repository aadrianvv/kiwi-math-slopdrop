"""Sanity checks for PROOF.md (not part of the proof).
A: exact rational check of identity (3).   B: variance inequality (4) by quadrature, n=2.
C: projection formula (2) in R^3 against convex-hull areas.
D: one-sided derivative bound and concavity of log V, n=3.
E: hit-and-run look at min covariance eigenvalue and p_j, n=16, N=48.  B-E are floating point."""
import random, itertools, numpy as np, sympy as sp
from scipy.spatial import HalfspaceIntersection, ConvexHull
rng=np.random.default_rng(1)

# A
x=sp.symbols('x1:3'); Q=sp.Rational; d=Q(1,3)
w=[(Q(1),Q(1,3)),(Q(-1,2),Q(1)),(Q(2,3),Q(-3,4))]; v=sp.Matrix([Q(3,5),Q(4,5)])
s=[sum(a*b for a,b in zip(wi,x)) for wi in w]
H=sp.eye(2)+sum(((1-t**2)**-3*sp.Matrix(wi)*sp.Matrix(wi).T for t,wi in zip(s,w)),sp.zeros(2))
Phi=sum(1/(1-t**2) for t in s); Y=H.inv()*v; DY=Y.jacobian(x)
g=sp.Matrix([sp.diff(Phi,t) for t in x]); L=DY.trace()-d*(g.T*Y)[0]; V=DY*Y-L*Y
diff=(DY*DY).trace()+d*(Y.T*sp.hessian(Phi,x)*Y)[0]-L**2-(V.jacobian(x).trace()-d*(g.T*V)[0])
ok=all(sp.nsimplify(diff.subs(dict(zip(x,p))))==0 for p in [(Q(1,7),Q(2,9)),(Q(-1,3),Q(3,11)),(Q(1,2),Q(-1,5))])
print("A identity exact at 3 rational points:",ok)

# B
worst=9e9
for trial in range(60):
    N=int(rng.integers(2,9)); W=rng.normal(size=(N,2))*np.exp(rng.normal(size=(N,1)))
    if trial%3==0: W[1:]=W[0]+0.05*rng.normal(size=(N-1,2))      # nearly parallel strips
    if np.linalg.svd(W)[1][-1]<1e-3: continue
    # sample uniformly from K by rejection from parallelogram of the best pair
    i,j=max(itertools.combinations(range(N),2),key=lambda p:abs(np.linalg.det(W[list(p)])))
    P=np.linalg.solve(W[[i,j]],rng.uniform(-1,1,(2,200000))).T
    P=P[np.all(abs(P@W.T)<1,axis=1)]
    if len(P)<2000: continue
    far=np.max(abs(P@W.T),axis=1)<1-1e-4                        # elsewhere use <v,H^-1 v> <= 1 (conservative)
    R=P[far]; b=(1-(R@W.T)**2)**-3; HH=np.eye(2)+np.einsum('kj,ja,jb->kab',b,W,W); HI=np.linalg.inv(HH)
    for th in np.linspace(0,np.pi,13):
        v=np.array([np.cos(th),np.sin(th)]); q=(np.einsum('a,kab,b->k',v,HI,v).sum()+(~far).sum())/len(P)
        worst=min(worst,np.mean((P@v)**2)/(q/36))
print("B min of  variance/(q/36)  (must be >=1): %.2f"%worst)

def poly(W,h):
    A=np.vstack([W,-W]); hs=np.hstack([A,-np.concatenate([h,h])[:,None]])
    return HalfspaceIntersection(hs,np.zeros(W.shape[1])).intersections
def facet(W,P,j):
    F=P[abs(P@W[j]-1)<1e-7]
    if len(F)<3: return 0.
    u=W[j]/np.linalg.norm(W[j]); B=np.linalg.svd(u[None])[2][1:]
    return ConvexHull(F@B.T).volume
# C, D
err=0; dmax=-9; conc=-9
for _ in range(20):
    W=rng.normal(size=(9,3)); P=poly(W,np.ones(9)); vol=ConvexHull(P).volume
    p=np.array([facet(W,P,j) for j in range(9)])/np.linalg.norm(W,axis=1)/vol
    v=rng.normal(size=3); v/=np.linalg.norm(v); u=rng.normal(size=3); u/=np.linalg.norm(u)
    pr=P-np.outer(P@u/(u@v),v); B=np.linalg.svd(u[None])[2][1:]          # oblique projection to u^perp
    area=ConvexHull(pr@B.T).volume
    err=max(err,abs(area-vol*(p@abs(W@v))/abs(u@v))/area)
    S=np.zeros(9); S[rng.choice(9,5,replace=False)]=1
    lv=lambda t: np.log(ConvexHull(poly(W,1+t*S)).volume)
    dmax=max(dmax,abs((lv(1e-5)-lv(0))/1e-5-2*(p@S))); conc=max(conc,lv(0)+lv(2)-2*lv(1))
print("C max relative error of (2): %.1e"%err); print("D slope error %.1e ; max second difference (<=0): %.3f"%(dmax,conc))

# E
n,N=16,48; W=rng.normal(size=(N,n))/np.sqrt(n); X=np.zeros((2000,n))
acc=[]
for it in range(3000):
    D=rng.normal(size=X.shape); a=X@W.T; c=D@W.T
    hi=np.min((np.sign(c)-a)/c,axis=1); lo=np.max((-np.sign(c)-a)/c,axis=1)
    X=X+(lo+(hi-lo)*rng.random(len(X)))[:,None]*D
    if it>=1000 and it%20==0: acc.append(X.copy())
Z=np.vstack(acc); S=abs(Z@W.T); ev=np.linalg.eigvalsh(Z.T@Z/len(Z))
print("E covariance eigenvalues min %.3f max %.3f; est. p_j min %.3f median %.3f"%(ev[0],ev[-1],*(np.quantile((S>.95).mean(0)/.1,[0,.5]))))
