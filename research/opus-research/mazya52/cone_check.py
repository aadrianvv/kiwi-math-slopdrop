# u=r^(-lam) f(theta), p-harmonic in R^3 minus the thin cone {theta<=t0}, f(t0)=0, f'(pi)=0.
# Checks that the growth exponent excess lam-beta scales like the relative capacity t0^(2-p) (1<p<2).
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
def zero(lam,p):
    c=lam*(2-(lam+1)*(p-1))
    def rhs(phi,y):              # phi=pi-theta, flux g=sin*Q^((p-2)/2)*f'
        f,fp,I=y
        Q=lam*lam*f*f+fp*fp; s=np.sin(phi); cot=np.cos(phi)/s
        # f''[1+(p-2)f'^2/Q] = c f - cot f' -(p-2) lam^2 f f'^2/Q
        return [fp,(c*f-cot*fp-(p-2)*lam**2*f*fp*fp/Q)/(1+(p-2)*fp*fp/Q),0]
    e=1e-6
    ev=lambda t,y:y[0]; ev.terminal=True
    s=solve_ivp(rhs,(e,np.pi-1e-7),[1,c*e/2,0],events=ev,rtol=1e-10,atol=1e-13,method='LSODA')
    return s.t_events[0][0] if len(s.t_events[0]) else None
for p in (1.3,1.5,1.7):
    beta=(3-p)/(p-1); print("p",p,"beta",beta)
    prev=None
    for a in 10.0**-np.arange(0.5,3.6,0.5):
        z=zero(beta+a,p)
        if z is None: print(a,None); continue
        t0=np.pi-z
        s="" if prev is None else "slope dlog a/dlog t0 = %.3f (2-p=%.2f)"%(np.log(a/prev[0])/np.log(t0/prev[1]),2-p)
        print("excess %.3e  t0 %.3e "%(a,t0),s); prev=(a,t0)
