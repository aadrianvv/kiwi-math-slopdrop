# Floating-point illustration, not part of the proof. No rotation number or kappa is prescribed here (y1=y2=0).
# n=3: truncated Newton: K = 1+eps*P4+sum c_l P_l (l even), L = ball of radius 1+y0; equal slab volumes |<x,xi>|<=h, h^2=3/7
import numpy as np, sys
from numpy.polynomial.legendre import legval, leggauss
h=np.sqrt(3/7)
def slab(coef,th,nf=60,ne=96):
    # coef: legendre coefficients of radial function (even)
    x,w=leggauss(nf); eta=(np.arange(ne)+.5)*np.pi/ne  # symmetric in eta -> [0,pi]
    t,wt=leggauss(80); vol=2*np.pi*(legval(t,coef)**3/3*wt).sum()
    out=[]
    for T in np.atleast_1d(th):
        # nu=(cosT,sinT,0); omega=cos f nu+ sin f(cos e *(-sinT,cosT,0)+ sin e e3); omega1=cos f cosT - sin f cos e sinT
        ce=np.cos(eta); f0=np.full(ne,np.arccos(h))
        for _ in range(60):
            R=legval(np.cos(f0)*np.cos(T)-np.sin(f0)*ce*np.sin(T),coef)
            f0=f0+0; new=np.arccos(h/R); d=abs(new-f0).max(); f0=new
            if d<1e-16: break
        f=np.outer(f0,(x+1)/2); R=legval(np.cos(f)*np.cos(T)-np.sin(f)*ce[:,None]*np.sin(T),coef)
        I=((R**3-(h/np.cos(f))**3)/3*np.sin(f)*w).sum(1)*f0/2
        out.append(vol-2*I.sum()*2*np.pi/ne)
    return np.array(out)
def ball(r): return 4*np.pi*r**3/3-2*np.pi*(r-h)**2*(2*r+h)/3
def solve(eps,N,it=6):
    ls=[0,2]+list(range(6,N+1,2)); 
    th=(np.arange(len(ls)+2)+.5)*np.pi/2/(len(ls)+2)
    def F(u):
        c=np.zeros(N+1); c[4]=eps; c[ls]=u[1:]; c[0]+=1
        return slab(c,th)-ball(1+u[0])
    u=np.zeros(len(ls)+1)
    for k in range(it):
        r=F(u); J=np.array([(F(u+1e-6*e)-F(u-1e-6*e))/2e-6 for e in np.eye(len(u))]).T
        du=np.linalg.lstsq(J,-r,rcond=1e-13)[0]; u=u+du
        print("  it",k,"res",abs(r).max(),"step",abs(du).max(),flush=True)
    c=np.zeros(N+1); c[4]=eps; c[ls]=u[1:]; c[0]+=1
    tt=np.linspace(0,np.pi/2,37); print("eps",eps,"N",N,"y0",u[0],"max defect fine grid",abs(slab(c,tt,80,140)-ball(1+u[0])).max()); print(np.round(c[::2],9))
if __name__=="__main__":
    for eps in (0.02,0.01):
        for N in (8,16,24): solve(eps,N)
