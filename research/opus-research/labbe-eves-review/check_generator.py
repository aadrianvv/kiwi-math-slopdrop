"""Floating-point check (evidence only) of Lemma 3 and of bound (10).
Lemma 3: V=(1/2,1), nu_1 = law of 1-exp(-X); prints max over y<=y1 of  A y^th / (c0(th) y^th)  (claim: <= -1/4).
(10): small part Lambda(du)=du on (0,1/2], P(X>x)=x^{-3/2} (x>=1); prints sup_s A'Phi_N/Gbar, and Psi_N(oo)/F_N(oo)."""
import numpy as np
trapz=np.trapezoid
def tail_nodes(a,n=4000):          # equal-probability-ish nodes for X with tail x^-a, exact weights on log grid
    e=np.linspace(0,60/a,n+1); x=np.exp((e[1:]+e[:-1])/2); w=np.exp(-a*e[:-1])-np.exp(-a*e[1:]); return x,w
# ---- Lemma 3, births+deaths from V only (others contribute <=0 by Jensen)
x,w=tail_nodes(.5); u=-np.expm1(-x)
eta=.5; ys=np.exp(-np.linspace(2,400,2000)); y1=max(y for y in ys if np.sqrt(y)*np.log(1/y)<=eta/4 and y<np.exp(-2))
for th in (.5,.1,.01,1e-3,1e-4):
    c0=np.sum(w*-np.expm1(-th*x)); best=-9
    for y in ys[ys<=y1][::5]:
        d=(1-(1-u)*y)*np.expm1(-th*x); b=(1-u)*y*(np.expm1(th*np.log((y*(1-u)+u)/y)))
        best=max(best,np.sum(w*(d+b))/c0)
    print("Lemma3 theta=%g  max ratio=%.4f (y1=%.2e)"%(th,best,y1))
# ---- bound (10)
x,w=tail_nodes(1.5,1500); u1=-np.expm1(-x); beta=np.sum(w*u1); h=.01; smax=400.; g=np.arange(0,smax,h)
def It(s): y=np.exp(-s); return s+np.log(y+.5)+np.array([np.sum(w*u1**2/(v+u1)) for v in np.atleast_1d(y)])
def St(s):
    y=np.exp(-s); return 1/1.0-y/(y+.5)+np.array([np.sum(w*u1**2*v/(v+u1)**2) for v in np.atleast_1d(y)])
I=It(g); Sg=St(g); mub=lambda r: np.where(r<1,1.,np.maximum(r,1)**-1.5)
c1=.5*(1-np.exp(-4*np.log(2)))/(4*np.log(2)); K=2/c1
def cum(f): return np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2*h)])
for N in (5,10,20,40,80,160,320):
    Fp=Sg/(1+I)*np.exp(-np.maximum(g-N,0)); F=cum(Fp)
    fF=lambda s:np.interp(s,g,F)
    J=np.zeros_like(g)
    for xx,ww in zip(x,w): J+=ww*(fF(g+xx)-F)
    P=cum(J/(1+I)); fP=lambda s:np.interp(s,g,P)
    Phi=lambda s:fF(s)-K*fP(s); sup=-9
    for s in np.arange(1,min(N+30,360),1.7):
        y=np.exp(-s); lo=np.linspace(np.log(2),s+5,6000); u=np.exp(-lo)   # nu(du)=du/u^2 -> e^{lo} dlo
        birth=u<=y; ell=-np.log1p(-u)
        # C1 interpolation error is damped by using linear pieces on a fine grid; small u cut at y e^-5
        D=(1-(1-u)*y)*(Phi(s+ell)-Phi(s)); B=np.where(birth,(1-u)*y*(Phi(s-np.log1p(u*(1-y)/y))-Phi(s)),0)
        A=trapz((D+B)*np.exp(lo),lo)+np.sum(w*(1-(1-u1)*y)*(Phi(s+x)-Phi(s)))
        G=1+y*(1/y-2)+y       # Gbar for Lambda=du on (0,1/2], nu_1 mass 1
        if It(np.array([s]))[0]>=2*beta+1: sup=max(sup,A/G)
    print("N=%d sup A'Phi_N/Gbar=%.4f  Psi_N(oo)/F_N(oo)=%.4f F_N(oo)=%.3f"%(N,sup,P[-1]/F[-1],F[-1]))
