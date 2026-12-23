"""Floating-point check (not used in the proof): degree-3 coefficient of D^2G(1)[Z_3,Z_m], G=normalised section function at fixed t=h.
Expected: m=0: -h Z_3'(h);  m=8,10: 0."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import gamma
from check_operator import Z,section
nx,nw=leggauss(24);th=np.arccos(nx)
for n in (3,5,6):
    lam=(n-2)/2;h=np.sqrt(3/(n+2));m0=2*np.pi**((n-1)/2)/gamma((n-1)/2)*(1-h*h)**((n-3)/2);W=nw*(1-nx**2)**(lam-.5)
    z3=Z(3,lam,np.cos(th))
    for m in (0,2,4,6,8,10):
        e=2e-3;S=lambda s,t:np.array([section(n,lambda a:1+s*e*Z(3,lam,np.cos(a))+t*e*Z(m,lam,np.cos(a)),x,h) for x in th])
        D=(S(1,1)-S(1,-1)-S(-1,1)+S(-1,-1))/(4*e*e)/m0
        print("n",n,"m",m,"coefficient %.6f"%(np.sum(W*D*z3)/np.sum(W*z3*z3)),"  -h Z_3'(h)=%.6f"%(-h*(Z(3,lam,h+1e-5)-Z(3,lam,h-1e-5))/2e-5) if m==0 else "")
