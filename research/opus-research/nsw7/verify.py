#!/usr/bin/env python3
"""Floating-point sanity checks for PROOF.md (illustration only; no part of the proof rests on them).
A: pointwise inequality Phi>=0.   B: the integrated identity beta*J = int Phi dm for sample non-even a.
C: direct inequality int r^2 a^{-b-1}(a*(-a')-a*(a')) dr >= 0 for random piecewise-linear convex a with centroid 0.
D: brute-force quantile functions q_delta of explicit planar densities g^{-b}, 2<b<3 (s<-1): test q+q''>=0.
E: negative control: same code as D for a nonconvex star body gauge must report a violation."""
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import solve_ivp, quad
rng=np.random.default_rng(1)

# A
n=2_000_000; b=2+10**rng.uniform(-3,1,n); r=10**rng.uniform(-2,2,n); t=10**rng.uniform(-2,2,n); k=10**rng.uniform(-1,1,n)
T=[(b-1)*(r+t), b*(r*k+t/k), r*r/t*k**b, t*t/r*k**-b]; Phi=T[0]-T[1]+T[2]+T[3]
print("A  min Phi/(sum of |terms|) =", (Phi/(T[0]+T[1]+T[2]+T[3])).min())

# B
def testB(b,A,dA,c):
    # a(r)=A(r+c), c chosen so that int r a^-b = 0
    f=lambda c:sum(quad(lambda r:r*A(r+c)**-b,*I,epsabs=1e-13,epsrel=1e-12,limit=400)[0] for I in((-np.inf,-3),(-3,0),(0,3),(3,np.inf)))
    c=brentq(f,-5,5,xtol=1e-14); a=lambda r:A(r+c); da=lambda r:dA(r+c); B=lambda r:A(c-r); db=lambda r:-dA(c-r)
    # transport ODE r a^-b dr = t B^-b dt, t~r at 0; J-integrand and Phi integrand against dm
    def rhs(r,y):
        t=y[0]; w=r*a(r)**-b
        k=B(t)/a(r)
        J=((r/a(r))*(a(r)-B(t)-(r-t)*da(r))+(t/B(t))*(B(t)-a(r)+(r-t)*db(t)))*w
        P=((b-1)*(r+t)-b*(r*k+t/k)+r*r/t*k**b+t*t/r*k**-b)*w
        return [w/(t*B(t)**-b),J,P]
    s=solve_ivp(rhs,(1e-4,60),[1e-4,0,0],method='DOP853',rtol=1e-11,atol=1e-14)
    t,J,P=s.y[:,-1]; R=60.
    E=(R-t)*(R*R*a(R)**-b-t*t*B(t)**-b)     # b * boundary term at the end point
    return b*J,P+E
for b in(2.1,2.5,2.9):
    A=lambda x:1+0.3*x*x+np.logaddexp(0,3*x); dA=lambda x:0.6*x+1.5*(1+np.tanh(1.5*x))
    print("B  b=%.1f  beta*J = %.9f   int Phi dm + boundary = %.9f"%((b,)+testB(b,A,dA,0)))

# C
x,wg=np.polynomial.legendre.leggauss(24)
def mom(r,w,k,b,z):
    n=len(r); ar=k+np.abs(np.subtract.outer(r,r))@w; sl=-1+2*np.concatenate([[0],np.cumsum(w)]); sl[-1]=1
    ic=np.empty(n+1); ic[:n]=ar-sl[:n]*(r-z); ic[n]=ar[-1]-sl[n]*(r[-1]-z)
    psi=np.array([np.max(-s*(r-z)-ar) for s in sl])+ic
    J1=I=N=0.
    for i in range(1,n):
        L,R=r[i-1],r[i]; X=(L+R)/2+(R-L)/2*x; W=wg*(R-L)/2; A=ic[i]+sl[i]*(X-z)
        J1+=np.sum(W*(X-z)*A**-b); q=np.sum(W*(X-z)**2*A**(-b-1)); I+=psi[i]*q; N+=abs(psi[i])*q
    T1=lambda A,c:A**(2-b)/(b-2)-c*A**(1-b)/(b-1)
    T2=lambda A,c:A**(2-b)/(b-2)-2*c*A**(1-b)/(b-1)+c*c*A**(-b)/b
    J1+=T1(ar[-1],ic[n])-T1(ar[0],ic[0])
    for p,c,A in((psi[n],ic[n],ar[-1]),(psi[0],ic[0],ar[0])): I+=p*T2(A,c); N+=abs(p)*T2(A,c)
    return J1,I,N
for b in(2.02,2.2,2.5,2.9,3.5):
    m=9
    for _ in range(1500):
        n=rng.integers(2,7); r=np.sort(rng.normal(size=n)*10**rng.uniform(-1,1.5)); w=np.exp(1.5*rng.normal(size=n)); w/=w.sum()
        k=1-(np.abs(np.subtract.outer(r,r))@w).min()
        z=brentq(lambda z:mom(r,w,k,b,z)[0],-1e5,1e5,xtol=1e-13); _,I,N=mom(r,w,k,b,z); m=min(m,I/N)
    print("C  b=%.2f  min normalised integral over 1500 random a: %.3e"%(b,m))

# D, E: f=(1+N)^-b, N a gauge; inner radial integral in closed form
def panels(kinks,m=40):
    ks=np.unique(np.concatenate([np.linspace(-np.pi,np.pi,49),kinks])); th=np.concatenate([(p+q)/2+(q-p)/2*xx for p,q in zip(ks[:-1],ks[1:])])
    return th,np.concatenate([(q-p)/2*ww for p,q in zip(ks[:-1],ks[1:])])
xx,ww=np.polynomial.legendre.leggauss(40)
def tail(N,phi,a,b,kinks):
    e=[(phi+s*np.pi/2+np.pi)%(2*np.pi)-np.pi for s in(1,-1)]
    th,W=panels(np.concatenate([kinks,e])); c=np.cos(th-phi); ok=c>1e-14; th,W,c=th[ok],W[ok],c[ok]; n=N(th); A=1+a*n/c
    return np.sum(W/n**2*(A**(2-b)/(b-2)-A**(1-b)/(b-1)))
def curv(N,b,delta,kinks,eta=0.02,M=180):
    tot=2*tail(N,0.3,0.,b,kinks)
    q=lambda p:brentq(lambda l:tail(N,p,np.exp(l),b,kinks)-delta*tot,-12,400,xtol=1e-13)
    best=9
    for p in np.linspace(0,np.pi,M,endpoint=False)+0.0037:
        l0,l1,l2=q(p),q(p+eta),q(p-eta); best=min(best,(np.exp(l1-l0)+np.exp(l2-l0)-2*np.cos(eta))/eta**2)
    return best
par=lambda e:(lambda th:np.maximum(np.abs(np.cos(th)),np.abs(np.sin(th))/e))
def hexg(th): return np.max([np.abs(np.cos(th)),np.abs(np.cos(th)*.3+np.sin(th)*2),np.abs(np.cos(th)*.8-np.sin(th)*.5)],axis=0)
def kink(N):
    t=np.linspace(-np.pi,np.pi,20001); v=N(t); d=np.abs(v[2:]-2*v[1:-1]+v[:-2]); j=np.where((d>20*np.median(d))&(d>=np.roll(d,1))&(d>=np.roll(d,-1)))[0]
    return t[j+1]
if __name__=="__main__":
    for nm,N,ks in(("square",par(1.),np.pi/4*np.arange(-3,4,2)),("rectangle 1:5",par(5.),np.array([1,-1,1,-1])*np.arctan(5.)+np.array([0,0,-np.pi,np.pi])),("hexagon",hexg,kink(hexg))):
        for b in(2.05,2.3,2.7):
            print("D  %-14s b=%.2f s=%.2f  min (q+q'')/q at delta=.45,.25,.05,.001:"%(nm,b,-1/(b-2)),["%.4f"%curv(N,b,dl,ks) for dl in(.45,.25,.05,.001)],flush=True)
    star=lambda th:(np.abs(np.cos(th))**.4+np.abs(np.sin(th))**.4)**2.5
    print("E  nonconvex gauge, b=2.7:",["%.4f"%curv(star,2.7,dl,np.pi/2*np.arange(-1,2)) for dl in(.45,.25,.05,.001)])
