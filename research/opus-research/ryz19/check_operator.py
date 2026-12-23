"""Floating-point checks (not used in the proof).
(1) linearised section volume at the ball: multiplier Z_l(h)
(2) derivative of the section volume at a non-round body = integral against kernel b(x,u) w.r.t. the round measure
(3) formula for kappa: reduction to order k^-2 for that kernel
"""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_gegenbauer, gamma
from scipy.optimize import brentq
def Z(l,lam,x): return eval_gegenbauer(l,lam,x)/eval_gegenbauer(l,lam,1.0)
GX,GW=leggauss(400)
def section(n,R,th,q):
    """vol_{n-1} of {z: z.nu_th=q} in body with radial function R(angle) (z1=axis). Uses polar coords in the plane about foot point."""
    # plane coordinates: s along e=(-sin,cos) in meridian plane, y in R^{n-2}; radial: volume=1/(n-1) int over directions of rad^{n-1}
    al=(GX+1)/2*np.pi; w=GW*np.pi/2
    nu=np.array([np.cos(th),np.sin(th)]);e=np.array([-np.sin(th),np.cos(th)])
    out=np.zeros_like(al)
    lo=np.zeros_like(al);hi=np.full_like(al,3.0)
    def G(r):
        s=r*np.cos(al);y=r*np.sin(al)
        z1=q*nu[0]+s*e[0];z2=q*nu[1]+s*e[1]
        rho=np.sqrt(z1**2+z2**2+y**2);ang=np.arctan2(np.sqrt(z2**2+y**2),z1)
        return rho-R(ang)
    for _ in range(60):
        mid=(lo+hi)/2;m=G(mid)>0;hi=np.where(m,mid,hi);lo=np.where(m,lo,mid)
    r=(lo+hi)/2
    Sn3=2*np.pi**((n-2)/2)/gamma((n-2)/2)
    return Sn3*np.sum(w*np.sin(al)**(n-3)*r**(n-1))/(n-1)
if __name__=="__main__":
    for n in (3,5,6):
        lam=(n-2)/2;h=np.sqrt(3/(n+2));eps=1e-4
        m0=2*np.pi**((n-1)/2)/gamma((n-1)/2)*(1-h*h)**((n-3)/2)
        for l in (1,2,3,4,5,8):
            d=[]
            for th in (0.3,1.1,2.0):
                A=[section(n,lambda a,s=s:1+s*eps*Z(l,lam,np.cos(a)),th,h) for s in (1,-1)]
                d.append((A[0]-A[1])/(2*eps)/m0-Z(l,lam,h)*Z(l,lam,np.cos(th)))
            print("n",n,"l",l,"Z_l(h)=%.6f"%Z(l,lam,h),"max defect of multiplier formula %.1e"%max(map(abs,d)))
