"""Floating sanity check (not part of any proof) of the positive formulas for J_r and L_r, case r=1.
r=1:  2^n J_1 = int_0^inf int_0^inf delta(p+u) e^{-pC} I_m(u) dp du,  m=n-1;  L_1 = pi * (part with s>u)."""
import numpy as np
from scipy.special import k0, gamma
from numpy.polynomial.legendre import leggauss
gx,gw=leggauss(60)
def nodes(brk):
    x=[];w=[]
    for a,b in zip(brk,brk[1:]):
        x.append((b-a)/2*gx+(a+b)/2); w.append((b-a)/2*gw)
    return np.concatenate(x),np.concatenate(w)
geo=[0]+[10.**e for e in range(-8,0)]+[.3,1,3,8,20,45]
z,zw=nodes(geo)                      # graded at 0 (log singularities)
k=lambda x:2*k0(np.abs(x))
def I(m,M,C):
    hi=np.sum(zw*(M+z)**(m-1)*np.exp(-(M+z)*C)*k(z))/gamma(m)
    s=M*np.array(geo)/45; x,w=nodes(s)   # x=M-s in (0,M)
    return hi, np.sum(w*(M-x)**(m-1)*np.exp(-(M-x)*C)*k(x))/gamma(m)
for n,X in ((4,1.0),(6,0.7),(9,2.0)):
    C=np.cosh(X); m=n-1; A=B=0.
    for u,wu in zip(z,zw):
        inner=np.sum(zw*k(z+u)/(z+u)*np.exp(-z*C)); a,b=I(m,u,C); A+=wu*inner*a; B+=wu*inner*b
    v=np.linspace(-40,40,400001); w=v+1j*np.pi; g=(X*X-w*w)*(2*C+2*np.cosh(v))**(-float(n)); h=v[1]-v[0]
    print("n=%d X=%.1f  2^nJ: %.8g vs %.8g   2^nL/pi: %.8g vs %.8g"%(n,X,2**n*np.sum(g).real*h,A+B,2**n*np.sum(w*g).imag*h/np.pi,A))
