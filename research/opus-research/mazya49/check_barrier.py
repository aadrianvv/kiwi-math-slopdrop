"""Floating point sanity checks (not part of the proof).
(1) slopes s1<s2 and the condition |zeta|<pi/2 for theta0 near omega, several omega (Proposition 1);
(2) sign of the residual of the barrier Psi_2 of section 3 (should be negative for large t)."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from slopes import slopes, J
pi=np.pi
def setup(om,m,d):
    th0=om-d; psi=th0-pi/2+np.arccos(-m)/2
    s1=slopes(m,psi,0,th0-pi/2,th0,1); s2=slopes(m,psi,th0-pi/2,om,d,1)
    A=lambda y:m+np.cos(2*(y-psi)); return th0,psi,s1,s2,A
print("omega/pi   m   delta   s1   s2   zeta=theta-y on the left and right pieces")
for om,m,d in [(.65*pi,.2,.05),(.75*pi,.2,.05),(pi,.2,.1),(1.4*pi,.1,.05),(1.6*pi,.05,.05),(2*pi,.05,.05),(2*pi,.05,.02)]:
    th0,psi,s1,s2,A=setup(om,m,d)
    r=solve_ivp(lambda x,y:1+s1[0]*A(y),(0,th0),[0.],rtol=1e-10,atol=1e-12,max_step=.01); zl=r.t-r.y[0]
    q=solve_ivp(lambda x,y:1+s2[0]*A(y),(th0,om),[th0-pi/2],rtol=1e-10,atol=1e-12,max_step=.01); zr=q.t-q.y[0]
    print("%.2f %.2f %.2f"%(om/pi,m,d),s1,s2,"left min/max-pi/2: %.4f %.1e"%(zl.min(),zl.max()-pi/2),"end %.1e"%(zl[-1]-pi/2),"right min %.4f end %.1e"%(zr.min(),zr[-1]))
# (2)
om,m,d=pi,.55,pi-2.551; th0,psi,s1,s2,A=setup(om,m,d); s2=s2[0]
B=lambda y:np.sin(2*(y-psi)); C=lambda y:m-np.cos(2*(y-psi)); dl=.25
ygrid=th0+np.concatenate([-np.geomspace(dl,1e-6,1500),[0],np.geomspace(1e-6,om-th0,2500)]); ygrid[-1]=om
xs=th0+.2
def H_of(sig,eps):                      # p on [th0-dl,th0+.2], then H to omega
    f=lambda x,p:A(x)*sig**2*p*p+2*B(x)*sig*p+C(x)+eps*p*p
    kw=dict(rtol=1e-11,atol=1e-15,method="DOP853"); H=np.zeros(len(ygrid))
    a=ygrid<th0; H[a]=1/solve_ivp(f,(th0,ygrid[0]),[eps],t_eval=ygrid[a][::-1],**kw).y[0][::-1]
    b=(ygrid>=th0)&(ygrid<=xs); r=solve_ivp(f,(th0,xs),[eps],t_eval=ygrid[b],dense_output=True,**kw); H[b]=1/r.y[0]
    c=ygrid>xs; H[c]=solve_ivp(lambda x,h:-A(x)*sig**2-2*B(x)*sig*h-C(x)*h*h-eps,(xs,om),[1/r.sol(xs)[0]],t_eval=ygrid[c],**kw).y[0]
    return H
def sig(eps): return brentq(lambda s:H_of(s,eps)[-1],s2-.05-60*eps,s2+.05+60*eps,xtol=1e-13)
def Phi(eps):
    s=sig(eps); H=H_of(s,eps); I=np.concatenate([[0],np.cumsum((H[1:]+H[:-1])/2*np.diff(ygrid))]); return s,H,I-I[-1]
for t in [100,300,1000,3000,10000]:
    e=lambda x:x**-1.5; h=t*.01
    (sm,_,Pm),(s,H,P),(sp,_,Pp)=Phi(e(t-h)),Phi(e(t)),Phi(e(t+h))
    E=(Pp-Pm)/(2*h); Et=(Pp-2*P+Pm)/h**2; Sdd=(sp-sm)/(2*h); y=ygrid
    R=-e(t)+Sdd+Et+E*(2*A(y)*s+A(y)*E+2*B(y)*H)
    print("t=%6d eps=%.2e sigma=%.5f max(R)/eps=%.3f max(E)/|eps'|=%.2f min E=%.3f"%(t,e(t),s,R.max()/e(t),E.max()/(1.5*t**-2.5),E.min()))
