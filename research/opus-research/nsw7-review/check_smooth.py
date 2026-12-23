#!/usr/bin/env python3
"""Referee check 3.  (i) sympy: the algebra of Step 5.  (ii) smooth even convex H, density H^-beta: q+q'' from half-plane
masses (graded Gauss-Legendre) against formula (3), (q+q'')>=0, and the bound 2q*int >= J of Step 4 with
J computed by explicitly solving the transport, and beta*J = int Phi dm."""
import numpy as np, sympy as sp
from scipy.optimize import brentq
r,t,a,b,k,B,ap,bp=sp.symbols('r t a b kappa beta ap bp',positive=True)
rd,td=a**B/r,b**B/t; P=r**2*a**-B; Q=t**2*b**-B
Pd=(2*r*a**-B-B*r**2*a**(-B-1)*ap)*rd; Qd=(2*t*b**-B-B*t**2*b**(-B-1)*bp)*td
Ed=(rd-td)*(P-Q)+(r-t)*(Pd-Qd)
I7=r/a*(a-b-(r-t)*ap)+t/b*(b-a+(r-t)*bp)
Phi=(B-1)*(r+t)-B*(r*k+t/k)+r**2/t*k**B+t**2/r*k**-B
print("beta*(7) - dE/dm - Phi =",sp.simplify(sp.powsimp(sp.expand((B*I7-Ed-Phi).subs(b,k*a)),force=True)))
th=1/(B-1); K=(t/r)**((1+th)/B)
rng=np.random.default_rng(5); fn=sp.lambdify((r,t,B),Phi.subs(k,K)-(B-1)*(r**th-t**th)*(r**(1-th)-t**(1-th)))
print("Phi at kappa=(t/r)^((1+th)/beta) equals the claimed lower bound (so it is the exact minimum over kappa): max dev %.1e"%max(abs(fn(*x)) for x in zip(rng.uniform(.1,3,200),rng.uniform(.1,3,200),rng.uniform(1.6,4,200))))
print("  hence for beta=1.7 the pointwise minimum is negative, e.g. r=1,t=3: %.4f"%sp.N(Phi.subs(k,K).subs({r:1,t:3,B:1.7})))
Hs={"tilted quartic+quad":(lambda x,y:1+.02*(x*x+y*y)+(x+3*y)**2+.5*np.sqrt(1+(2*x-y)**4)),
    "log-cosh slabs":(lambda x,y:4.5+.01*(x*x+y*y)+np.logaddexp(4*(x+.2*y),-4*(x+.2*y))+3*np.logaddexp(y-3*x-2,-y+3*x-2)),
    "nearly linear":(lambda x,y:.1+1e-4*(x*x+y*y)+np.sqrt(.01+(x-y)**2)+np.sqrt(.04+(.1*x+y)**2))}
# lines through 0 near which H bends (direction (a,b): a x+b y=0); quadrature panels are graded towards them
bend={"tilted quartic+quad":[(1,3),(2,-1)],"log-cosh slabs":[(1,.2),(-3,1)],"nearly linear":[(1,-1),(.1,1)]}
xg,wg=np.polynomial.legendre.leggauss(12); D2=.02*2.**np.arange(0,62)
def panels(e):
    e=np.unique(e); e=e[np.r_[True,np.diff(e)>1e-13*(1+abs(e[1:]))]]; m=(e[1:]+e[:-1])/2; h=(e[1:]-e[:-1])/2
    return (m[:,None]+h[:,None]*xg).ravel(),(h[:,None]*wg).ravel()
def chord(nm,p,T,extra=()):
    c,sn=np.cos(p),np.sin(p); ks=[-T*(a*c+b*sn)/(-a*sn+b*c) for a,b in bend[nm]]+list(extra)
    return panels(np.concatenate([np.r_[k-D2,k,k+D2] for k in ks]))
for nm,H in Hs.items():
    for be in(2.05,2.8):
        f=lambda u,v:H(u,v)**-be
        def N(p,s):
            c,sn=np.cos(p),np.sin(p); S=0.; Ts,Wt=panels(np.r_[0.,D2[:45]])
            for z,w in zip(Ts,Wt):
                r_,w_=chord(nm,p,s+z); S+=w*(w_*f((s+z)*c-r_*sn,(s+z)*sn+r_*c)).sum()
            return S
        tot=2*N(.3,0.); mn=9
        for dl in(.3,):
            q=lambda p:brentq(lambda l:N(p,np.exp(l))-dl*tot,-5,22,xtol=1e-13)
            p=.9; h=.02; q0,q1,q2=[np.exp(q(x)) for x in(p,p+h,p-h)]; D=(q1+q2-2*np.cos(h)*q0)/(2*(1-np.cos(h)))
            c,sn=np.cos(p),np.sin(p); F=lambda s:f(q0*c-s*sn,q0*sn+s*c); hh=1e-4*(1+q0)
            Rr,w=chord(nm,p,q0); rho=(w*F(Rr)).sum(); z=(w*Rr*F(Rr)).sum()/rho
            HH=lambda e,s:H((q0+e)*c-s*sn,(q0+e)*sn+s*c)
            dH=(HH(hh,Rr)-HH(-hh,Rr))/(2*hh); S=(w*(Rr-z)**2*HH(0,Rr)**(-be-1)*dH).sum()
            # J: solve transport by interpolation in log r
            lr=np.linspace(-14,14,56001); rr=np.exp(lr); A=HH(0,z+rr); BB=HH(0,z-rr); st=lr[1]-lr[0]
            ca,cb=rr*rr*A**-be,rr*rr*BB**-be
            up=lambda v:np.concatenate([[v[0]*st/2],v[0]*st/2+np.cumsum((v[1:]+v[:-1])/2*st)])
            ma,mb=up(ca),up(cb); lim=ma[-1]; mb*=lim/mb[-1]
            sel=(ma>1e-9*lim)&(ma<lim*(1-1e-7)); tt=np.exp(np.interp(ma[sel],mb,lr)); x=rr[sel]
            aa=A[sel]; bb=HH(0,z-tt); e=1e-5; da=(HH(0,z+x*(1+e))-HH(0,z+x*(1-e)))/(2*e*x); db=(HH(0,z-tt*(1+e))-HH(0,z-tt*(1-e)))/(2*e*tt)
            J=(((x/aa)*(aa-bb-(x-tt)*da)+(tt/bb)*(bb-aa+(x-tt)*db))*ca[sel]).sum()*st; kk=bb/aa
            ph=(be-1)*(x+tt)-be*(x*kk+tt/kk)+x*x/tt*kk**be+tt*tt/x*kk**-be; IP=(ph*ca[sel]).sum()*st
            E=lambda i:(x[i]-tt[i])*(x[i]**2*aa[i]**-be-tt[i]**2*bb[i]**-be)
            print("%-20s b=%.2f d=%.2f  (q+q'')/q: masses %.6f formula %.6f | 2qS %.5e >= J %.5e ; beta*J %.5e intPhi+E %.5e ; min Phi %.1e"%(nm,be,dl,D/q0,be*S/rho/q0,2*q0*S,J,be*J,IP+E(-1)-E(0),ph.min()),flush=True)
