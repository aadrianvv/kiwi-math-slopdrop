"""Floating-point sanity checks for Theorems A and B in STATUS.md (not part of the proofs).
Run: python verify_revolution.py   (numpy, scipy)"""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import minimize_scalar, brentq
Q=lambda f,a,b,**k: quad(f,a,b,limit=400,epsabs=1e-12,epsrel=1e-12,**k)[0]
# ---- Theorem A, d=4: K={|y|<=R, zm(|y|)<=z<=zp(|y|)}, non-symmetric, with a cylinder part and a flat bottom
R=1.; zp=lambda s:.4+1.1*(1-s**2)+.3*(1-s); dzp=lambda s:-2.2*s-.3
s0=.3; zm=lambda s:-.2-.8*(1-max(s,s0)**2)**1.; dzm=lambda s:(1.6*s if s>s0 else 0.)
sp=lambda s:np.hypot(1,dzp(s)); sm=lambda s:np.hypot(1,dzm(s))
p,q=zm(R),zp(R); m=lambda s:(zp(s)+zm(s))/2; h=lambda s:zp(s)-zm(s)
def r(z):
    if p<=z<=q: return R
    f=(lambda s:zp(s)-z) if z>q else (lambda s:z-zm(s))
    return 0. if f(0.)<0 else brentq(f,s0 if z<p else 0.,R)
pts=[p,q]
def area(al,be): # section volume / (pi sqrt(1+be^2))
    return Q(lambda z:max(r(z)**2-(al+be*z)**2,0.),zm(0),zp(0),points=pts)
def balance(al,be): # surface{y1>l}-surface{y1<l}
    c=lambda z,s:np.clip((al+be*z)/s,-1,1); l=lambda z:al+be*z
    f=lambda s:s*s*(c(zp(s),s)*sp(s)+c(zm(s),s)*sm(s))
    return -4*np.pi*(Q(f,1e-12,R,points=[s0,.5,.7])+R*R*Q(lambda z:np.clip(l(z)/R,-1,1),p,q))
I=lambda x:Q(lambda s:s*s*(sp(s)-sm(s)),0,x,points=[min(s0,x)])
U=lambda x:R*(q-p)+Q(lambda s:s*(sp(s)+sm(s)),x,R)
def G(x): # left side of (3)
    return h(x)/(2*x)*I(x)+Q(lambda s:s*((m(s)-m(x))*(sp(s)+sm(s))+h(s)*(sp(s)-sm(s))/2),x,R)+R*(q-p)*(m(R)-m(x))
print("Theorem A checks (d=4)")
for x in (.45,.6,.8):
    be=2*x/h(x); al=-be*m(x)
    o=minimize_scalar(lambda a:-area(a,be),bounds=(al-.4,al+.4),method='bounded',options=dict(xatol=1e-9))
    e=1e-4; k=lambda x:h(x)/(2*x); d=lambda f:(f(x+e)-f(x-e))/(2*e)
    print(f" rho={x}: argmax alpha {o.x:.6f} vs formula {al:.6f};  balance {balance(al,be):.8f} vs -4pi*G/k {-4*np.pi*G(x)/k(x):.8f};  G' {d(G):.7f} vs k'I-m'U {d(k)*I(x)-d(m)*U(x):.7f}")
# ---- Theorem B: leading coefficient, any d
print("Theorem B checks: V_tau(median)/(3 a theta^2 * int t^2) -> 1")
from numpy.polynomial.legendre import leggauss
x,w=leggauss(60)
for d in (3,4,5):
    a=.05; rr=lambda z:np.sqrt(1-z*z)+a*z**3; dr=lambda z:-z/np.sqrt(1-z*z)+3*a*z*z
    ph=x*np.pi/2; t=np.sin(ph); wt=w*np.pi/2*np.cos(ph)**(d-3)   # weight (1-t^2)^{(d-4)/2}dt
    def zt(tau,th):
        z=tau+0*t
        for _ in range(200): z=tau+th*t*rr(z)
        return z
    dens=lambda z:rr(z)**(d-2)*np.sqrt(1+dr(z)**2)
    def F(tau,th):
        z=zt(tau,th); return np.sum(wt*np.sum(dens(z[:,None]*(x[None]+1)/2)*w[None],1)*z/2)
    def Vt(tau,th):
        z=zt(tau,th); return np.sum(wt*rr(z)**(d-2)*dr(z)/(1-th*t*dr(z)))
    for th in (.1,.05,.025):
        tau=brentq(lambda T:F(T,th),-.1,.1,xtol=1e-15); print(f" d={d} theta={th}: tau={tau:.3e} ratio {Vt(tau,th)/(3*a*th**2*np.sum(wt*t*t)):.5f}")
