# Referee's own check (floating point). (A) variation formula (2.1) by finite differences of the first moment;
# (B) symbol (3.2): T~ W_{l-1} against the two-term prediction, k^2*relative error must stay bounded.
import numpy as np
from scipy.special import roots_gegenbauer, eval_gegenbauer, gammaln
from scipy.optimize import brentq
def geg(l,al,x): # normalised
    return eval_gegenbauer(l,al,x)/eval_gegenbauer(l,al,1.0)
class Mer:
    # origin-symmetric meridian: X odd cos freq, Y odd sin freq
    X=lambda s,u: np.cos(u)+0.03*np.cos(3*u)-0.004*np.cos(5*u)
    Xp=lambda s,u:-np.sin(u)-0.09*np.sin(3*u)+0.02*np.sin(5*u)
    Y=lambda s,u: 1.02*np.sin(u)-0.02*np.sin(3*u)+0.005*np.sin(5*u)
    Yp=lambda s,u:1.02*np.cos(u)-0.06*np.cos(3*u)+0.025*np.cos(5*u)
m=Mer()
def chord(x,a):
    dx=m.X(x+a)-m.X(x-a);dy=m.Y(x+a)-m.Y(x-a);L=np.hypot(dx,dy)
    n1,n2=dy/L,-dx/L; return n1,n2,n1*m.X(x+a)+n2*m.Y(x+a)
def e0(x,u,a):
    n1,n2,q=chord(x,a); return (n1*m.X(u)+n2*m.Y(u)-q)/(np.cos(u-x)-np.cos(a))
g=lambda u:(m.X(u)*m.Xp(u)+m.Y(u)*m.Yp(u))/np.sin(u)
S=lambda u:np.hypot(m.Xp(u),m.Yp(u))
ss=lambda u:-S(u)*m.Y(u)/m.Xp(u)
def sph(f,x,a,al,N=400): # mean over {w.nu_x=cos a}, eta-weight (1-eta^2)^(al-1/2)
    et,w=roots_gegenbauer(N,al) if al>0 else (np.cos((np.arange(N)+.5)*np.pi/N),np.ones(N))
    w=w/w.sum(); u=np.arccos(np.clip(np.cos(a)*np.cos(x)-np.sin(a)*np.sin(x)*et,-1,1)); return (w*f(u)).sum()
def B(x,u,a,n): lam=(n-2)/2; return (np.sin(x)/chord(x,a)[1])**(n-1)*(e0(x,u,a)*e0(x,-u,a))**lam
def Bf(x,u,a,n): lam=(n-2)/2; return (np.sin(x)/chord(x,a)[1])**(n-3)*(e0(x,u,a)*e0(x,-u,a))**(lam-1)
def T(f,x,a,n): return sph(lambda u:f(u)*B(x,u,a,n),x,a,n/2-.5)   # sphere S^{n+1}: weight (1-eta^2)^{(n-2)/2}
def Tf(f,x,a,n): return sph(lambda u:f(u)*Bf(x,u,a,n),x,a,(n-3)/2) # S^{n-1}: (1-eta^2)^{(n-4)/2}
def moment(x,a,n,tau,psi): # n2^{-1} int (z.e) dz / (kappa_{n-2}) for body displaced by tau*psi*N; plane fixed
    n1,n2,q=chord(x,a); lam=(n-2)/2
    X=lambda u:m.X(u)+tau*psi(u)*m.Yp(u)/S(u); Y=lambda u:m.Y(u)-tau*psi(u)*m.Xp(u)/S(u)
    p=lambda u:n1*X(u)+n2*Y(u)-q
    up=brentq(p,x+a-.05,x+a+.05,xtol=1e-15); um=brentq(p,x-a-.05,x-a+.05,xtol=1e-15)
    lo,hi=sorted([abs(um),up if up<np.pi else 2*np.pi-up])
    # integrate over sigma: section profile parametrised by u in [lo,hi]; substitute u=mid+half*sin
    N=400; th,w=np.polynomial.legendre.leggauss(N); ph=th*np.pi/2; u=(lo+hi)/2+(hi-lo)/2*np.sin(ph); du=(hi-lo)/2*np.cos(ph)*np.pi/2*w
    h=1e-5; Xd=(X(u-2*h)-8*X(u-h)+8*X(u+h)-X(u+2*h))/(12*h)
    sg=(q*n1-X(u))/n2; D=n2**2*Y(u)**2-(q-n1*X(u))**2
    return n2**(-2*lam-2)*np.sum(-sg*Xd*np.maximum(D,0)**lam*du)
from math import gamma,pi
kap=lambda d:pi**(d/2)/gamma(d/2+1)
surf=lambda d:d*kap(d) # |S^{d-1}|
print("(A) (2.1) vs finite differences")
for n in (3,5,6):
    a=1.0;s=np.sin(a);lam=(n-2)/2
    m1=surf(n+1)*s**(n-1)/surf(n) # m1/kappa_{n-2}
    psi=lambda u:np.cos(4*u)+.3*np.cos(2*u)+.2
    for x in (0.7,1.3):
        t=1e-3; f=lambda tt:moment(x,a,n,tt,psi)
        fd=(f(-2*t)-8*f(-t)+8*f(t)-f(2*t))/(12*t)/m1
        Psi=lambda u:ss(u)*psi(u); h=1e-4
        dPsi=lambda u:(Psi(u-2*h)-8*Psi(u-h)+8*Psi(u+h)-Psi(u+2*h))/(12*h)/np.sin(u)
        r=T(dPsi,x,a,n)+(2*lam+1)/s**2*Tf(lambda u:g(u)*Psi(u),x,a,n)
        print(n,x,"moment",f(0)/m1,"T[g]",T(g,x,a,n),"| fd",fd,"(2.1)",r)
print("(B) symbol (3.2): k, k^2*err (full first order), k^2*err (first-order term dropped)")
for n in (3,5,6):
    a=1.0;s=np.sin(a);lam=(n-2)/2;cot=1/np.tan(a)
    r=.5*lam*(lam+1)*cot; rn=.5*lam*(lam-1)*cot
    M=64; xs=(np.arange(M)+.25)*2*np.pi/M; h=4.3e-3
    def der(F,x): return (F(x-2*h)-8*F(x-h)+8*F(x+h)-F(x+2*h))/(12*h)
    sym={}
    lim=lambda F,u:(F(u+1e-4)+F(u-1e-4))/2 if False else F(u+1e-6)
    for sg in (1,-1):
        d=1e-3
        def reg(F,x,u): # removable singularity of e0 at u=x+-a : average symmetric Richardson
            return (4*(F(x,u+d)+F(x,u-d))/2-(F(x,u+2*d)+F(x,u-2*d))/2)/3
        b1=np.array([reg(lambda X,U:B(X,U,a,n),x,x+sg*a) for x in xs])
        db=np.array([der(lambda y:reg(lambda X,U:B(X,U,a,n),y,x+sg*a),x) for x in xs])
        dbf=np.array([der(lambda y:reg(lambda X,U:Bf(X,U,a,n),y,x+sg*a),x) for x in xs])
        ff=lambda x:reg(lambda X,U:Bf(X,U,a,n),x,x+sg*a)*g(x+sg*a)
        f=np.array([ff(x) for x in xs]);fp=np.array([der(ff,x) for x in xs]);gg=g(xs+sg*a)
        be=b1+sg*np.sin(xs)/s*f
        bm=-(lam+1)*db+(rn-r)/s*np.sin(xs)*f-sg/s*(np.sin(xs)*(lam*dbf*gg+fp)+(2*lam+1)*np.cos(xs)*f)
        assert np.isfinite(be).all() and np.isfinite(bm).all()
        fr=np.arange(-20,21); E=np.exp(-1j*np.outer(fr,xs))/M
        sym[sg]=(E@be,E@(sg*r*be+bm))
    fr=np.arange(-20,21)
    logc=gammaln(2*lam+2)-gammaln(lam+1)-(lam+1)*np.log(2*s)
    for l in (24,48,96,192):
        k=l+lam; X0=[0.5,0.9,1.4,2.0]; W=lambda u:geg(l-1,lam+1,np.cos(u)); J=lambda u:-(2*lam+1)/(k*k-lam*lam)*geg(l,lam,np.cos(u))
        e1=e2=0
        for x in X0:
            ex=T(W,x,a,n)+(2*lam+1)/s**2*Tf(lambda u:g(u)*J(u),x,a,n)
            ex*=k**(lam+1)/np.exp(logc)
            Wj=np.array([geg(l-1+j,lam+1,np.cos(x)) for j in fr])
            pr=lambda o:sum((np.exp(-sg*1j*pi*(lam+1)/2+sg*1j*k*a)*((sym[sg][0]+o*1j*sym[sg][1]/k)*Wj).sum()) for sg in(1,-1)).real
            nor=np.abs(Wj).max(); e1=max(e1,abs(ex-pr(1))/nor); e2=max(e2,abs(ex-pr(0))/nor)
        print(n,l,round(k*k*e1,3),round(k*k*e2,3))
