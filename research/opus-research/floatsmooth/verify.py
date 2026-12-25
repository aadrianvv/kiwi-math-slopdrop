"""Floating-point illustration only (no step of the proof depends on it).
(A) checks the exact identity  2q(q+q'')rho = int Phi dm + beta int s^2 a^{-beta-1} D ds  on a smooth non-symmetric chord;
(B) min over directions of q+q'' (quantiles computed from half-plane masses) for two densities with a unique mode at 0;
(C) plateau example k(x)h(y): the point (a,0) lies on an arc of quantile lines (a corner)."""
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

# ---------- (A)
beta=2.3
Q=np.array([[1.0,.3],[.3,.6]])
def H(x): 
    v=Q@x; return 1+x@v+0.4*(x[0]-0.5*x[1])**4
def gH(x):
    c=1.6*(x[0]-0.5*x[1])**3
    return 2*Q@x+c*np.array([1,-0.5])
phi=0.7; w=np.array([np.cos(phi),np.sin(phi)]); p=np.array([-np.sin(phi),np.cos(phi)]); q=0.8
INF=np.inf
kw=dict(limit=400,epsabs=1e-12,epsrel=1e-11)
def line(f): return quad(f,-INF,0,**kw)[0]+quad(f,0,INF,**kw)[0]
c=line(lambda r:r*H(q*w+r*p)**-beta)/line(lambda r:H(q*w+r*p)**-beta)
X=lambda s:q*w+(c+s)*p
a=lambda s:H(X(s))
lhs=2*q*beta*line(lambda s:s*s*a(s)**(-beta-1)*(gH(X(s))@w))
mp=lambda r:quad(lambda s:s*a(s)**-beta,0,r,**kw)[0]
mm=lambda t:quad(lambda s:s*a(-s)**-beta,0,t,**kw)[0]
M=quad(lambda s:s*a(s)**-beta,0,INF,**kw)[0]; M2=quad(lambda s:s*a(-s)**-beta,0,INF,**kw)[0]
# Gauss-Legendre in r on (0,R), substitution r=R u/(1-u)
xs,ws=np.polynomial.legendre.leggauss(160); u=(xs+1)/2; ws=ws/2
rs=u/(1-u); jac=1/(1-u)**2
tot=0
for r,j,wt in zip(rs,jac,ws):
    # compare tails for accuracy
    tail=quad(lambda s:s*a(s)**-beta,r,INF,**kw)[0]
    t=brentq(lambda t:quad(lambda s:s*a(-s)**-beta,t,INF,**kw)[0]-tail,1e-12,50*(1+r),xtol=1e-13)
    A,B=a(r),a(-t); k=B/A
    Phi=(beta-1)*(r+t)-beta*(r*k+t/k)+r*r/t*k**beta+t*t/r*k**-beta
    Dp=H(-X(-t))-H(X(r))+gH(X(r))@(X(r)+X(-t))
    Dm=H(-X(r))-H(X(-t))+gH(X(-t))@(X(r)+X(-t))
    dm=r*A**-beta; dtdr=dm/(t*B**-beta)
    assert Phi>-1e-9 and Dp>-1e-9 and Dm>-1e-9
    tot+=wt*j*(Phi*dm+beta*r*r*A**(-beta-1)*Dp+beta*t*t*B**(-beta-1)*Dm*dtdr)
print("(A) M+ - M- = %.1e ; lhs %.10f rhs %.10f"%(M-M2,lhs,tot))

# ---------- (B)
def support_curv(rho,delta,n=1440):
    """rho(phi,t): density of omega.x; returns min over phi of q+q'' by second differences of q on the circle"""
    ph=np.arange(n)*2*np.pi/n; qs=[]
    for f in ph[:n//4+3]: qs.append(brentq(lambda t:rho(f,t)-delta,1e-9,400,xtol=1e-14))
    qs=np.array(qs); h=ph[1]
    return min((qs[2:]-2*np.cos(h)*qs[1:-1]+qs[:-2])/(2-2*np.cos(h))), qs
# product Laplace f=exp(-|x|-|y|)/4: tail of c x + s y in closed form
def lap(f,t):
    c,s=abs(np.cos(f)),abs(np.sin(f))
    if abs(c-s)<1e-7: c+=1e-7
    return (c*c*np.exp(-t/c)-s*s*(np.exp(-t/s) if s>1e-12 else 0))/(2*(c*c-s*s)) 
for d in (.45,.25,.05,.01): print("(B) exp(-|x|_1), delta=%.2f: min(q+q'') = %.5f"%(d,support_curv(lap,d,360)[0]))
# Lomax type f = C (1+|x|_inf)^-(2+al): mass of a half-plane by layers = mixture of uniform squares
def sq_tail(f,t):       # uniform on [-1,1]^2, P(w.x>t), t>=0
    c,s=sorted((abs(np.cos(f)),abs(np.sin(f))),reverse=True)
    if t>=c+s: return 0.
    if t>=c-s: return (c+s-t)**2/(8*c*s) if s>1e-12 else (1-t)/2
    return (c-t)/(2*c)
def lomax(al):
    C=al*(al+1)          # density of the sup-norm radius R: C R (1+R)^-(2+al)
    xs,ws=np.polynomial.legendre.leggauss(60)
    def F(f,t):
        c,s=abs(np.cos(f)),abs(np.sin(f)); r0=t/(c+s); r1=t/abs(c-s) if abs(c-s)>1e-9 else np.inf
        g=lambda v:(1/v-1)   # v=1/(1+R)
        def I(v0,v1): v=(v1-v0)/2*xs+(v1+v0)/2; return (v1-v0)/2*sum(w*C*(1/x-1)*x**al*sq_tail(f,t/(1/x-1)) for x,w in zip(v,ws))
        vb,vm=1/(1+r0),(0 if r1==np.inf else 1/(1+r1))
        # tail near v=0 handled by substitution on dyadic pieces
        tot=0; hi=vm
        if vm<vb: tot+=I(vm,vb) if vm>0 else 0
        if vm==0: hi=vb
        for _ in range(60): tot+=I(hi/2,hi); hi/=2
        return tot
    return F
for al in (1.0,.3):
    F=lomax(al)
    for d in (.4,.1): print("(B) (1+|x|_inf)^-%.1f, delta=%.2f: min(q+q'') = %.5f"%(2+al,d,support_curv(F,d,72)[0]))
# ---------- (C) f = k(x)h(y), h bump on [-1,1], k=1 on [-1,1], k=exp(-chi(x)), chi flat to infinite order at |x|=1
from numpy.polynomial.legendre import leggauss
xs,ws=leggauss(200)
h=np.exp(-1/(1-xs**2)); hm=sum(ws*h)
kk=lambda x: np.where(abs(x)<=1,1.,np.exp(-20*np.where(abs(x)>1,(abs(x)-1),0)**1*np.exp(-1/np.maximum(abs(x)-1,1e-9))))
Km=2*(1+quad(lambda x:float(kk(np.array(x))),1,30,limit=300)[0])
Kt=lambda x: (Km/2 - x)/Km      # P(first coordinate > x), |x|<=1
a0=.3
for eps in (0,.05,.2,.5,.69): print("(C) slope %.2f: mass to the right of the line through (0.3,0): %.15f"%(eps,sum(ws*h*Kt(a0+eps*xs))/hm))
