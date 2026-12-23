"""Own section-area code (polar coordinates in the cutting plane), used for the ball multiplier and for Newton.
Body of revolution in R^n, radial function R(t), t=xi_1 = cos(polar angle), axis e1.
Plane {x.nu=h}, nu=(cos th, sin th,0..).  Section is star-shaped about h nu; point h nu + rho*(cos al*T + sin al*eta),
T=(-sin th, cos th), eta unit in the remaining n-2 directions.  Area = |S^{n-3}| int_0^pi rho^{n-1}/(n-1) sin^{n-3}(al) d al."""
import numpy as np
from scipy.special import gammaln
from functools import lru_cache
@lru_cache(None)
def leg(N): return np.polynomial.legendre.leggauss(N)
def Zall(LM,t,n):
    lam=(n-2)/2; t=np.asarray(t); Z=np.empty((LM+1,)+t.shape); Z[0]=1; Z[1]=t
    for l in range(1,LM): Z[l+1]=(2*(l+lam)*t*Z[l]-l*Z[l-1])/(l+2*lam)
    return Z
def dZall(Z,t,n):   # derivative by differentiating the recurrence
    lam=(n-2)/2; LM=Z.shape[0]-1; d=np.zeros_like(Z); d[1]=1
    for l in range(1,LM): d[l+1]=(2*(l+lam)*(Z[l]+t*d[l])-l*d[l-1])/(l+2*lam)
    return d
def section(c,th,h,n,NA=400,jac=False):
    """c: Z-coefficients of R. returns (sum over the al-grid) A(th), dA/dc ; constant |S^{n-3}| dropped"""
    LM=len(c)-1
    if n%2: al=np.pi*np.arange(NA+1)/NA; w=np.full(NA+1,np.pi/NA); w[0]/=2; w[-1]/=2   # trapezoid: smooth periodic for n odd
    else:
        x,wx=leg(NA); al=np.arccos(x); w=wx/np.sin(al)
    A=np.empty(len(th)); J=np.empty((len(th),LM+1)) if jac else None
    for i,t0 in enumerate(th):
        rho=np.full(al.shape,np.sqrt(max(c[0]**2-h*h,.01)))
        for it in range(25):
            p1=h*np.cos(t0)-rho*np.sin(t0)*np.cos(al); r=np.sqrt(h*h+rho*rho); t=p1/r
            Z=Zall(LM,t,n); dZ=dZall(Z,t,n); R=c@Z; dR=c@dZ
            G=r-R; dt=(-np.sin(t0)*np.cos(al))/r-p1*rho/r**3
            dG=rho/r-dR*dt; s=G/dG; rho=rho-s
            if np.max(abs(s))<1e-14: break
        ww=w*np.sin(al)**(n-3)
        A[i]=np.sum(ww*rho**(n-1))/(n-1)
        if jac: J[i]=(Z/dG)@(ww*rho**(n-2))
    return (A,J) if jac else A
