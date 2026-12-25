"""Referee's own test of identity (1) of floatsmooth.  Floating point, illustration only.
f=(1+N(x)^2)^(-beta) (unnormalised), N a norm.  LEFT side: q solved from half-plane masses (1-d polar integral, closed
radial part) and q'' by central differences: no formula of the proof enters.  RIGHT side: the three integrals of (1)."""
import numpy as np
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss
GX,GW=leggauss(60)
def gl(f,pts):
    s=0.
    for a,b in zip(pts[:-1],pts[1:]):
        if b>a: s+=(b-a)/2*np.dot(GW,f((b-a)/2*GX+(a+b)/2))
    return s
def poly(vs):                       # polygonal norm sum |v.x| : non-smooth
    vs=np.array(vs,float)
    N=lambda x,y: sum(abs(v[0]*x+v[1]*y) for v in vs)
    def g(x,y):
        s=[np.sign(v[0]*x+v[1]*y) for v in vs]
        return sum(a*v[0] for a,v in zip(s,vs)),sum(a*v[1] for a,v in zip(s,vs))
    kinks=[np.arctan2(-v[0],v[1]) for v in vs]
    return N,g,kinks
def smooth():                       # smooth, not elliptic: chords are asymmetric
    v=np.array([1.,.4]);w=np.array([-.3,.8]);u=np.array([.5,-.2])
    def S(x,y): return (v[0]*x+v[1]*y)**4+(w[0]*x+w[1]*y)**4+(x*x+y*y)**2*.05
    N=lambda x,y:S(x,y)**.25
    def g(x,y):
        a=4*(v[0]*x+v[1]*y)**3;b=4*(w[0]*x+w[1]*y)**3;c=.2*(x*x+y*y);k=.25*S(x,y)**-.75
        return k*(a*v[0]+b*w[0]+c*x),k*(a*v[1]+b*w[1]+c*y)
    return N,g,[]
def run(name,Ng,beta,frac,phi):
    N,g,kinks=Ng
    F=lambda th,R:(1+(R*N(np.cos(th),np.sin(th)))**2)**(1-beta)/(2*(beta-1)*N(np.cos(th),np.sin(th))**2)
    def brk(lo,hi,extra=8):
        p=list(np.linspace(lo,hi,extra+1))
        for k in kinks:
            for j in range(-3,4):
                if lo<k+j*np.pi<hi: p.append(k+j*np.pi)
        return sorted(p)
    tot=gl(lambda th:F(th,0*th),brk(0,2*np.pi,16))
    mass=lambda ph,t:gl(lambda th:F(th,t/np.cos(th-ph)),brk(ph-np.pi/2,ph+np.pi/2,24))
    Q=lambda ph:brentq(lambda t:mass(ph,t)/tot-frac,1e-9,1e3,xtol=1e-15,rtol=1e-15)
    q0=Q(phi)
    d2=lambda h:(Q(phi+h)-2*q0+Q(phi-h))/h**2
    h=.02; q2=(4*d2(h/2)-d2(h))/3
    w=np.array([np.cos(phi),np.sin(phi)]);p=np.array([-w[1],w[0]])
    H=lambda x,y:1+N(x,y)**2
    def dH(x,y): a,b=g(x,y);n=2*N(x,y);return n*a,n*b
    # line integrals by s=tan(u), with kinks as breakpoints
    kr=[q0*np.tan(k-phi) for k in kinks]
    line=lambda f:gl(lambda u:f(np.tan(u))/np.cos(u)**2,sorted(list(np.linspace(-np.pi/2,np.pi/2,25))+[np.arctan(r) for r in kr]))
    ft=lambda r:H(q0*w[0]+r*p[0],q0*w[1]+r*p[1])**-beta
    rho=line(ft);c=line(lambda r:r*ft(r))/rho
    X=lambda s:(q0*w[0]+(c+s)*p[0],q0*w[1]+(c+s)*p[1])
    a=lambda s:H(*X(s))
    ks=[r-c for r in kr]
    def tail(sg,r):                 # int_r^inf tau a(sg tau)^-beta dtau
        u0=np.arctan(r);ps=sorted(list(np.linspace(u0,np.pi/2,13))+[np.arctan(sg*k) for k in ks if sg*k>r])
        return gl(lambda u:np.tan(u)*a(sg*np.tan(u))**-beta/np.cos(u)**2,ps)
    match=lambda r:brentq(lambda v:tail(-1,np.tan(v))/tail(1,r)-1,1e-13,np.pi/2-1e-9,xtol=1e-15,rtol=1e-14)
    inv=lambda t:brentq(lambda v:tail(1,np.tan(v))/tail(-1,t)-1,1e-13,np.pi/2-1e-9,xtol=1e-15,rtol=1e-14)
    I=np.zeros(3);mn=np.full(3,np.inf)
    ub=sorted([0,.02,.1,.3,.6,.9,1.2,1.45,np.pi/2]+[np.arctan(k) for k in ks if k>0]+[inv(-k) for k in ks if k<0])
    for A,B in zip(ub[:-1],ub[1:]):
        if B-A<1e-12: continue
        x,wt=leggauss(24)
        for uu,ww in zip((B-A)/2*x+(A+B)/2,(B-A)/2*wt):
            r=np.tan(uu)
            if r>3e3: continue      # integrands O(r^(2-2 beta))
            t=np.tan(match(r));ar=a(r);bt=a(-t);k=bt/ar
            Phi=(beta-1)*(r+t)-beta*(r*k+t/k)+r*r/t*k**beta+t*t/r*k**-beta
            xr=np.array(X(r));xt=np.array(X(-t))
            Dp=H(*(-xt))-ar+np.dot(dH(*xr),xr+xt);Dm=H(*(-xr))-bt+np.dot(dH(*xt),xr+xt)
            dm=r*ar**-beta;dt=dm/(t*bt**-beta);J=ww/np.cos(uu)**2
            v=(Phi,Dp,Dm);mn=np.minimum(mn,v)
            I+=J*np.array([Phi*dm,beta*r*r*ar**(-beta-1)*Dp,beta*t*t*bt**(-beta-1)*Dm*dt])
    print(f"{name:22s} beta={beta} delta={frac} phi={phi}: LHS {2*q0*(q0+q2)*rho:.7f}  RHS {I.sum():.7f} = {I[0]:.6f}+{I[1]:.6f}+{I[2]:.6f}  min(Phi,D+,D-)={mn.min():.1e}")
P1=poly([(1,.3),(.2,1.5),(-.7,.9)]);P2=poly([(1,1),(1,-1)])
for ph in (.4,1.1,2.3): run("smooth, asymmetric",smooth(),2.3,.2,ph)
run("smooth, asymmetric",smooth(),2.05,.4,.4)
for ph in (.5,1.7): run("polygon norm (6-gon)",P1,2.2,.15,ph)
run("polygon norm (6-gon)",P1,2.05,.42,2.6)
run("sup-type norm (square)",P2,2.4,.3,.35)
