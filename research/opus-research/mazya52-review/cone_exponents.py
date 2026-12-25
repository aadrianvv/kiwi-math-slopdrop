"""Referee's own check (floating point, exploratory).  Singular p-harmonic functions
u=|x|^(-lam) f(phi) in R^n outside the closed cone of half-angle t0 about the ray phi=pi, f=0 on the cone.
With f'/f=-lam*tan(psi) the angular equation becomes the smooth first-order ODE
  psi'(cos^2 psi+(p-1) sin^2 psi) = E cos^2 psi+(p-1) lam sin^2 psi-(n-2) cot(phi) sin psi cos psi,
E=(p-1)(lam-beta), beta=(n-p)/(p-1), psi(0)=0; the cone starts where psi=pi/2."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import hyp2f1
def end(ex,n,p):
    """x=log tan(phi/2) at which f vanishes; in this variable the thin-cone limit is x -> infinity"""
    lam=(n-p)/(p-1)+ex; E=(p-1)*ex
    def rhs(x,y):
        s,c=np.sin(y[0]),np.cos(y[0]); si=1/np.cosh(x); co=-np.tanh(x)
        return [(si*(E*c*c+(p-1)*lam*s*s)-(n-2)*co*s*c)/(c*c+(p-1)*s*s)]
    ev=lambda x,y:y[0]-np.pi/2; ev.terminal=True
    x0=-14.
    s=solve_ivp(rhs,(x0,60.),[E*2*np.exp(x0)/(n-1)],method='DOP853',rtol=1e-11,atol=1e-300,events=ev)
    return s.t_events[0][0] if len(s.t_events[0]) else 60.
def excess(t0,n,p):
    X=-np.log(np.tan(t0/2))          # phi=pi-t0
    return np.exp(brentq(lambda L:end(np.exp(L),n,p)-X,-32,3,xtol=1e-9))
if __name__=="__main__":
    print("A. half-space: p=2 must give excess 1 (Poisson kernel)")
    for n in (3,4,5): print("  n=%d p=2 excess %.8f"%(n,excess(np.pi/2,n,2.)))
    print("B. p=2,n=3 against Legendre: P_nu(-cos t0)=0, lam=nu+1, excess=nu")
    for t0 in (1.,.3,.05):
        P=lambda nu:hyp2f1(-nu,nu+1,1,(1+np.cos(t0))/2)
        print("  t0=%.2f ODE %.8f Legendre %.8f"%(t0,excess(t0,3,2.),brentq(P,1e-3,.9)))
    print("C. n=2 half-plane against the elementary quadrature")
    from scipy.integrate import quad
    for p in (1.3,1.6):
        ex=excess(np.pi/2,2,p); lam=ex+(2-p)/(p-1)
        q=quad(lambda s:(np.cos(s)**2+(p-1)*np.sin(s)**2)/((p-1)*(ex*np.cos(s)**2+lam*np.sin(s)**2)),0,np.pi/2)[0]
        print("  p=%.1f lam %.8f, half-opening %.8f (pi/2=%.8f)"%(p,lam,q,np.pi/2))
    print("D. thin cones, p<n-1: local slope of log(excess) against log(t0);")
    print("   gamma ~ t0^(n-1-p) predicts slope n-1-p; gamma^(1/(p-1)) would predict (n-1-p)/(p-1)")
    for n,p in ((3,1.4),(4,1.5),(4,2.5),(5,2.5),(5,3.),(5,3.5),(6,4.)):
        T=[1e-2,1e-3,1e-4,1e-6,1e-8]; X=[excess(t,n,p) for t in T]
        sl=[np.log(X[i+1]/X[i])/np.log(T[i+1]/T[i]) for i in range(4)]
        print("  n=%d p=%.1f slopes %s   n-1-p=%.2f  (n-1-p)/(p-1)=%.2f"%(n,p," ".join("%.3f"%s for s in sl),n-1-p,(n-1-p)/(p-1)))
    print("E. p=n-1=3: gamma ~ log(1/t0)^(-2); excess*L^2 should level off, excess*L should tend to 0")
    for t in (1e-2,1e-3,1e-4,1e-6,1e-8):
        x=excess(t,4,3.); L=np.log(1/t); print("  t0=%.0e excess %.5f  *L^2 %.4f  *L %.4f"%(t,x,x*L*L,x*L))
    print("F. p>n-1: a ray has positive capacity, so the excess must stay bounded below as t0->0")
    for n,p in ((3,2.5),(4,3.5)):
        print("  n=%d p=%.1f"%(n,p)," ".join("%.4f"%excess(t,n,p) for t in (1e-1,1e-2,1e-4,1e-6)))
    print("G. half-space, n=3: lam-beta must be >0, and lam -> 1 as p -> n (x_n/|x|^2 is n-harmonic)")
    for p in (1.1,1.3,1.6,2.,2.4,2.7,2.9,2.99,2.999):
        x=excess(np.pi/2,3,p); b=(3-p)/(p-1); print("  p=%.3f beta %.5f excess %.5f lam %.5f"%(p,b,x,b+x))
    print("H. monotone in the obstacle (n=3): excess for t0 = 0.01,0.1,0.5,1,2,2.8")
    for p in (1.5,2.5): print("  p=%.1f"%p," ".join("%.4f"%excess(t,3,p) for t in (.01,.1,.5,1.,2.,2.8)))
