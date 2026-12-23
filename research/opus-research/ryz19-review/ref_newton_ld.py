"""80-bit version (np.longdouble) of ref_newton: function values in long double, Newton steps with double Jacobian.
Tests whether the residual keeps falling below 1e-16 (true solution) or meets a plateau (obstruction)."""
import numpy as np
from ref_section import *
from ref_newton import solve
Q=np.longdouble; PI=Q('3.14159265358979323846264338327950288')
def legq(N):
    x=leg(N)[0].astype(Q)
    for _ in range(3):
        p0=np.ones_like(x); p1=x.copy()
        for k in range(1,N): p0,p1=p1,((2*k+1)*x*p1-k*p0)/(k+1)
        d=N*(x*p1-p0)/(x*x-1); x=x-p1/d
    p0=np.ones_like(x); p1=x.copy()
    for k in range(1,N): p0,p1=p1,((2*k+1)*x*p1-k*p0)/(k+1)
    d=N*(x*p1-p0)/(x*x-1); return x,2/((1-x*x)*d*d)
def Zq(LM,t):
    Z=np.empty((LM+1,)+t.shape,Q); Z[0]=1; Z[1]=t
    for l in range(1,LM): Z[l+1]=((2*l+1)*t*Z[l]-l*Z[l-1])/(l+1)
    return Z
def secq(c,t0,h,NA):     # n=3, t0=cos th
    al=PI*np.arange(NA+1)/NA; w=np.full(NA+1,PI/NA); w[0]/=2; w[-1]/=2; ca=np.cos(al); A=np.empty(len(t0),Q)
    for i,ct in enumerate(t0):
        st=np.sqrt(1-ct*ct); rho=np.full(NA+1,np.sqrt(1-h*h),Q)
        for it in range(12):
            r=np.sqrt(h*h+rho*rho); p1=h*ct-rho*st*ca; t=p1/r; Z=Zq(len(c)-1,t); R=c@Z
            if it<8:
                e=Q(0); dR=c.astype(float)@dZall(Z.astype(float),t.astype(float),3)
            s=(r-R)/(rho/r-dR*((-st*ca)/r-p1*rho/r**3)); rho=rho-s
            if np.max(abs(s))<1e-18: break
        A[i]=(w*rho*rho).sum()/2
    return A
h=np.sqrt(Q(3)/5)
for eps,LMs in ((.01,(9,15,21,27,33,39)),(.02,(17,25,33,41,49,57,65))):
    for LM in LMs:
        c0=solve(3,eps,LM)[0]; c=c0.astype(Q); c[3]=Q(eps)
        t,wt=legq(2*LM+20); odd=np.arange(1,LM+1,2); un=[0]+[l for l in odd if l!=3]
        Zt=Zq(LM,t); P=((Zt*wt)/((Zt**2)@wt)[:,None])[odd]
        _,J=section(c0,np.arccos(t.astype(float)),float(h),3,300,jac=True); JJ=(P.astype(float)@J)[:,un]
        for it in range(4):
            F=P@secq(c,t,h,300); c[un]-=np.linalg.solve(JJ,F.astype(float))
        tt=np.cos(np.linspace(0,np.pi/2,41)).astype(Q)
        print(f'eps={eps} LM={LM} Galerkin res {float(max(abs(P@secq(c,t,h,300)))):.1e}  max|A(h)-A(-h)|={float(np.max(abs(secq(c,tt,h,420)-secq(c,-tt,h,420)))):.2e}  |c_LM|={float(abs(c[LM])):.1e}',flush=True)
