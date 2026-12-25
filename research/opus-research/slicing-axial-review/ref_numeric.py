"""Referee: floating-point / high-precision tests (exploration, not proof). Own code; exact piecewise integration, no quadrature."""
import numpy as np, sys
from scipy.optimize import minimize
from scipy.spatial import ConvexHull
from math import factorial
rng=np.random.default_rng(20261225)
def mom(t,f,k,j):
    """int t^j f^k over piecewise linear f (nodes t,f>=0), j=0,2, via exact integration in f or Gauss-Legendre 40 nodes"""
    x,w=GL; a,b=t[:-1,None],t[1:,None]; T=a+(b-a)*x; F=f[:-1,None]+(f[1:]-f[:-1])[:,None]*x
    return float(((b-a)*w*T**j*F**k).sum())
g=np.polynomial.legendre.leggauss(60); GL=((g[0]+1)/2,g[1]/2)
def J(t,f,m): return 3*mom(t,f,m,2)*mom(t,f,m+2,0)**m/mom(t,f,m,0)**(m+3)
def logJ(t,f,m): 
    f=f/f.max(); return np.log(3*mom(t,f,m,2))+m*np.log(mom(t,f,m+2,0))-(m+3)*np.log(mom(t,f,m,0))
def prof(z):
    """concave nonincreasing from free parameters: gaps, slopes (cumulative), end value"""
    k=(len(z)-1)//2; t=np.concatenate([[0],np.cumsum(np.exp(z[:k]))]); t/=t[-1]
    s=np.cumsum(np.exp(z[k:2*k])); s[0]=0 if z[k]<-6 else s[0]
    f=np.concatenate([[0],-np.cumsum(s*np.diff(t))]); e=1/(1+np.exp(-z[-1])); return t,(f-f[-1])+(e/(1-e+1e-300))*(-f[-1]) if e<1-1e-12 else np.ones(k+1)
# 1. ascent over profiles with 4 kinks, many starts and many m
print("1. maximise log J over 5-piece profiles (bound 0)")
for m in (1,1.0001,1.01,1.2,1.5,2,2.5,3,4,6,8,8.3,9,15,40,200):
    best=-9
    for it in range(12):
        def F(z):
            z=np.clip(z,-12,12); t,f=prof(z); return -logJ(t,f,m)
        r=minimize(F,rng.normal(size=11)*2,method='Nelder-Mead',options=dict(maxiter=2500,xatol=1e-9,fatol=1e-14)); best=max(best,-r.fun)
    cone=logJ(np.array([0,1.]),np.array([1.,0]),m)
    print("   m=%-7g sup found %.2e   cone %.5f"%(m,best,cone))
# 2. the two-parameter family on a fine grid in (p,l): sign and shape of l -> F
print("2. family phi_{p,l}: min of F=-log J on grid, and # of sign changes of dF/dl (allowed: 0, or one from + to -)")
from mpmath import mp, mpf
mp.dps=60
def Bfun(p,l,m):
    p,l,m=mpf(p),mpf(l),mpf(m); u=m+1; X=1-l; W=X**u
    A=p+(1-W)/u; Ap=p+(1-W*X**2)/(u+2)
    T=p**3/3+p*p*(1-W)/u+2*p*((1-W)/u-(1-W*X)/(u+1))+((1-W)/u-2*(1-W*X)/(u+1)+(1-W*X*X)/(u+2))
    return (m+3)/A-m*X*X/Ap-(p+l)**2/T, (m+3)*mp.log(A)-m*mp.log(Ap)-mp.log(3*T)
worst=1; bad=0; kinds={}
for m in (1,1.001,1.1,1.5,2,3,5,9,30):
    for p in (0,1e-4,1e-2,.05,.1,.2,.35,.5,.7,1,1.5,2,3,5,20,500):
        ls=[mpf(10)**(-k/4) for k in range(24,2,-1)]+[mpf(i)/60 for i in range(11,60)]+[1-mpf(10)**(-k) for k in range(2,16,2)]
        v=[Bfun(p,l,m) for l in ls]; s=''.join('+' if b>0 else '-' for b,_ in v)
        r=s[0]+''.join(b for a,b in zip(s,s[1:]) if a!=b); kinds[r]=kinds.get(r,0)+1; bad+=r not in('+','+-'); worst=min(worst,min(x for _,x in v))
print("   patterns",kinds," bad:",bad," min F: %.2e"%float(worst))
# 3. hypotheses: m<1, and concave but increasing / unimodal profiles
print("3. m<1, cone:",["m=%g: %.6f"%(m,np.exp(logJ(np.array([0,1.]),np.array([1.,0]),m))) for m in (.3,.7,.9,.99,1)])
print("   increasing phi=t: ",["m=%g: %.3f"%(m,np.exp(logJ(np.array([0,1.]),np.array([0.,1]),m))) for m in (1,2,5,20)])
print("   phi=min(1,(1-e+t)): ",["%.6f"%np.exp(logJ(np.array([0,e,1.]),np.array([1-e*.5,1,1]),2)) for e in (.3,.1,.03)])
# 4. Case B carried out numerically
print("4. Case B on phi with phi(h)=0 and three kinks; J before / after, concavity of both perturbed roots")
from scipy.optimize import fsolve
N=200001; t=np.linspace(0,1,N); trap=lambda y:np.trapezoid(y,t)
for m in (1,1.7,3,8):
    y1,y2,y3=.0,.35,.7; w=(.3,.6,1.1); phi=sum(c*np.maximum(t-y,0) for c,y in zip(w,(y1,y2,y3))); phi=phi[-1]-phi
    f1=w[0]*t+w[1]*np.maximum(t-y2,0); f2=w[2]*np.maximum(t-y3,0); E=[np.ones(N),f1,f2]
    L=np.array([[trap(phi**(m-1)*e*q) for e in E] for q in (np.ones(N),t*t)]); k=np.linalg.svd(L)[2][2]
    ks=sum(c*e for c,e in zip(k,E)); k=k if ks[-1]<0 else -k; ks=sum(c*e for c,e in zip(k,E)); k=k/abs(ks).max()
    s=.05
    # solve Psi(s k + a e1 + b e2)=0 in the plane k + span(rows of L)
    R=L/np.linalg.norm(L,axis=1)[:,None]
    def Psi(x):
        c=s*k+x@R; kap=sum(ci*e for ci,e in zip(c,E)); d=phi**(m-1)*np.maximum(phi+kap,0)-phi**m; return [trap(d),trap(d*t*t)]
    x=fsolve(Psi,[0,0],xtol=1e-13); c=s*k+x@R; kap=sum(ci*e for ci,e in zip(c,E)); up=phi**(m-1)*np.maximum(phi+kap,0); dn=2*phi**m-up
    JJ=lambda F:3*trap(t*t*F)*trap(F**((m+2)/m))**m/trap(F)**(m+3)
    def conc(F,upto): G=np.maximum(F,0)**(1/m); G=G[:upto]; return np.diff(G,2).max(), np.diff(G).max()
    e=int((phi+kap>0).sum())-1
    print("   m=%g  J %.8f -> %.8f, %.8f ; end point %.4f ; max 2nd diff %.1e, %.1e ; min dn %.1e"%(m,JJ(phi**m),JJ(up),JJ(dn),t[e],conc(up,e)[0],conc(dn,N-1)[0],dn.min()))
# 5. bodies: warped / non-warped sections satisfying the hypotheses of Theorem A, exact polytope moments
def L(P):
    P=np.asarray(P); n=P.shape[1]; h=ConvexHull(P); c0=P.mean(0); V=0; M1=np.zeros(n); M=np.zeros((n,n))
    for sx in h.simplices:
        T=P[sx]-c0; v=abs(np.linalg.det(T))/factorial(n); S=T.sum(0); V+=v; M1+=v*S/(n+1); M+=v*(T.T@T+np.outer(S,S))/((n+1)*(n+2))
    C=M/V-np.outer(M1,M1)/V**2; return (np.linalg.det(C)/V**2)**(1/(2*n))*12**.5
def rot(N): a=2*np.pi/N; return np.array([[np.cos(a),-np.sin(a),0],[np.sin(a),np.cos(a),0],[0,0,1]])
def orb(x,N): return [e*np.linalg.matrix_power(rot(N),k)@y for y in x for k in range(N) for e in (1,-1)]
print("5. hill-climb of L_K/L_cube, K=-K in R^3 with C_N rotation (N=3 is outside Corollary 3)")
for N_ in (3,4,5,6,7):
    best=0
    for st in range(6):
        x=rng.normal(size=(rng.integers(1,4),3)); v=L(orb(x,N_)); sg=.4
        for it in range(500):
            y=x+sg*rng.normal(size=x.shape)*(rng.random(x.shape)<.5); l=L(orb(y,N_))
            if l>v: x,v=y,l
            else: sg=max(sg*.985,1e-4)
        best=max(best,v)
    print("   N=%d  %.8f"%(N_,best)); sys.stdout.flush()
from itertools import permutations,product
print("6. hill-climb, sign changes in all coordinates + permutations of x2..xn (Corollary 1)")
for n,its in ((3,500),(4,150)):
    best=0
    for st in range(4):
        x=np.abs(rng.normal(size=(2,n))); 
        def body(x): return np.unique(np.round([np.r_[z[0],z[1:][list(q)]]*e for z in x for q in permutations(range(n-1)) for e in product((1,-1),repeat=n)],10),axis=0)
        v=L(body(x)); sg=.3
        for it in range(its):
            y=np.abs(x+sg*rng.normal(size=x.shape)); l=L(body(y))
            if l>v: x,v=y,l
            else: sg=max(sg*.98,1e-4)
        best=max(best,v)
    print("   n=%d  %.8f"%(n,best)); sys.stdout.flush()
print("7. Lemma 2: hill-climb of 12 L_B^2 over planar B with C_N symmetry, N odd")
def L2(x,N): 
    a=2*np.pi*np.arange(N)/N; P=np.array([[r*np.cos(b+c),r*np.sin(b+c)] for r,c in x for b in a]); return L(P)**2
for N_ in (3,5,7,9):
    best=0
    for st in range(8):
        x=np.c_[rng.uniform(.5,1,3),rng.uniform(0,6,3)]; v=L2(x,N_); sg=.3
        for it in range(500):
            y=x+sg*rng.normal(size=x.shape); l=L2(y,N_)
            if l>v: x,v=y,l
            else: sg=max(sg*.985,1e-4)
        best=max(best,v)
    P=np.cos(np.pi/N_); print("   N=%d  max 12 L_B^2 found %.6f ; regular N-gon %.6f"%(N_,best,12*(1+2*P*P)/6/(2*N_*np.sin(np.pi/N_)*P)))
print("8. dictionary: J = 12 Var / exp(2 h_alpha), alpha = 1+2/m, density phi^m/(2A)")
t=np.linspace(0,1,400001); I=lambda y:np.trapezoid(y,t)
for m in (1,2,5,9.5):
    phi=np.minimum(1,1.3*(1-.8*t)); A=I(phi**m); a=1+2/m; f=phi**m/(2*A); ha=np.log(2*I(f**a))/(1-a)
    print("   m=%g  %.12f  %.12f"%(m,3*I(t*t*phi**m)*I(phi**(m+2))**m/A**(m+3),24*I(t*t*f)/np.exp(2*ha)))
print("NUMERICS DONE")
