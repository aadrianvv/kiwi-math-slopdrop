# numerical checks for PROOF.md (exploratory floating point; the proof does not use them)
import numpy as np
from math import comb, factorial, pi, gamma
from scipy.spatial import ConvexHull
from scipy.optimize import minimize
rng=np.random.default_rng(0)
det=lambda a,b:a[0]*b[1]-a[1]*b[0]
def rpoly(m):
    while True:
        t=np.sort(rng.random(m)*np.pi); V=np.c_[np.cos(t),np.sin(t)]*(1+.3*rng.random((m,1)))
        X=np.vstack([V,-V])@rng.normal(size=(2,2)); h=ConvexHull(X).vertices
        if len(h)>=6: return X[h]
def data(W):
    N=len(W); d=np.array([det(W[i],W[(i+1)%N]) for i in range(N)]); D=np.roll(W,-1,0)-W
    A=d.sum()/2; Q=lambda p:sum(det(D[i],p)**2/d[i] for i in range(N))
    e=np.array([det(W[i-1],W[(i+1)%N]) for i in range(N)]); a=np.roll(d,1); om=(a+d-e)/(a*d)
    M=sum(np.outer(D[i],D[i])/d[i] for i in range(N))
    return A,om.sum()/2,np.linalg.det(M),Q,d,a,e,om
r=[0]*5; mx=0; mn=9
for _ in range(3000):
    W=rpoly(rng.integers(3,9)); N=len(W); A,B,dM,Q,d,a,e,om=data(W); P=A*B
    r[0]=max(r[0],abs(sum(om[i]*Q(W[i]) for i in range(N))/(2*dM)-1))            # (2.5)
    i=0; u,v,w=W[-1],W[0],W[1]; al,b,E=a[0],d[0],e[0]; lam,mu,s=b/E,al/E,(al+b)/E
    c1=(2*s*Q(w)-2*A)/E-4*(s-1)**2*lam/mu; c2=(2*s*Q(u)-2*A)/E-4*(s-1)**2*mu/lam
    def f(t):
        Z=W.copy(); Z[0]=(lam+t)*u+(mu-t)*w; Z[N//2]=-Z[0]; q=data(Z); return 2*q[0]*q[1]+q[2]
    # exact dependence on the slide: f(t)-(s-1)^2/s*(c1/(lam+t)+c2/(mu-t)) is constant
    g=lambda t:f(t)-(s-1)**2/s*(c1/(lam+t)+c2/(mu-t)); h=1e-2*min(lam,mu,(s-1),1-abs(lam-mu))
    r[1]=max(r[1],abs(g(h)-g(-h))/f(0))
    mx=max(mx,2*P+dM); mn=min(mn,dM/P); r[2]=max(r[2],dM)
print("identity sum omega Q = 2 det M, rel err",r[0]); print("slide formula, rel err",r[1])
print("max 2P+det M",mx,"<= 32;  max det M",r[2],"<= 16;  min det M/P",mn,">= 1")
def vol(t):  # |K^diamond| from the polynomial t
    n=len(t)-1; return factorial(n)/factorial(2*n)*sum(comb(n,k)*t[k] for k in range(n+1))
def joinscale(Y,p,q):
    n=len(p); k=len(Y)
    fun=lambda z:.5*z[n]**2+.5*z[n+1]**2-q@z[:n]; jac=lambda z:np.r_[-q,z[n],z[n+1]]
    G=np.vstack([np.c_[-Y,np.ones(k),np.zeros(k)],np.c_[Y,np.ones(k),np.zeros(k)],np.c_[Y,np.zeros(k),np.ones(k)],np.c_[-Y,np.zeros(k),np.ones(k)]])
    off=np.r_[np.zeros(2*k),-Y@p,Y@p]
    r=minimize(fun,np.r_[p/2,1,1],jac=jac,constraints={'type':'ineq','fun':lambda z:G@z+off,'jac':lambda z:G},method='SLSQP',options=dict(ftol=1e-12,maxiter=300))
    return r.x[n]+r.x[n+1]
def mc(Y,X,ns):
    """Y vertices of K° up to sign, X vertices of K up to sign; hit fraction of K^diamond in K x K°"""
    n=Y.shape[1]; bx=np.abs(X).max(0); by=np.abs(Y).max(0); hit=0
    def samp(C,b):
        while True:
            z=(2*rng.random(n)-1)*b
            if np.abs(C@z).max()<=1: return z
    for _ in range(ns): hit+=joinscale(Y,samp(Y,bx),samp(X,by))<=1+1e-7
    return hit/ns
t=np.arange(3)*pi/3; hx=np.c_[np.cos(t),np.sin(t)]; hy=np.c_[np.cos(t+pi/6),np.sin(t+pi/6)]/np.cos(pi/6)
I=np.array([4,4]); H=np.array([18,24,18.])
z3=np.zeros((3,1)); Y=np.vstack([np.c_[hy,z3],[0,0,1]]); X=np.vstack([np.c_[hx,z3+1],np.c_[hx,z3-1]]); T=np.convolve(H,I); ns=3000
fr=mc(Y,X,ns); print("hexagon x I: Monte Carlo fraction",fr,"+-",(fr*(1-fr)/ns)**.5,"predicted",vol(T)/12, "value",vol(T))
Z=np.zeros((3,2)); Y=np.vstack([np.c_[hy,Z],np.c_[Z,hy]]); X=np.array([np.r_[a,s*b] for a in hx for b in hx for s in(1,-1)]); T=np.convolve(H,H)
fr=mc(Y,X,ns); print("hexagon x hexagon: Monte Carlo fraction",fr,"+-",(fr*(1-fr)/ns)**.5,"predicted",vol(T)/13.5,"value",vol(T),"cube",256/24)
om=lambda n:pi**(n/2)/gamma(n/2+1)
print("balls (n+1)! omega_n^2/8^n:",[round(factorial(n+1)*om(n)**2/8**n,4) for n in range(1,12)])
