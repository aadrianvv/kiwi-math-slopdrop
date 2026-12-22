"""Sanity checks for PROOF.md (exploratory; the proof does not depend on them).
Run:  python check.py      (numpy, scipy, sympy; about a minute)
 1  symbolic: composition identities (3.1),(3.2), edge barrier identity (4.1)
 2  numeric:  kappa from the phase ODE against (1+k l1)(1+k l2)=4, cross-terms included
 3  numeric:  signs of the residuals of the profile barriers Z_+, Z_-
 4  numeric:  Newton solution of the PDE in a truncated half-strip with *unrelated* data at the far end:
              u_s -> kappa in the middle; differences of two solutions flatten and keep one sign
"""
import numpy as np, sympy as sp
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
import scipy.sparse as S, scipy.sparse.linalg as sla

# 1 ---------------------------------------------------------------
x,y=sp.symbols('x y'); q11,q12,q22,g,a=sp.symbols('q11 q12 q22 gamma a',positive=True)
u=sp.Function('u')(x,y)
Q=lambda p,q:q11*p[0]*q[0]+q12*(p[0]*q[1]+p[1]*q[0])+q22*p[1]*q[1]
gr=lambda f:(sp.diff(f,x),sp.diff(f,y)); lap=lambda f:sp.diff(f,x,2)+sp.diff(f,y,2)
res=lambda f:lap(f)+Q(gr(f),gr(f))
F=sp.log(1+a*(sp.exp(g*u)-1))/g
Fp=a*sp.exp(g*u)/(1+a*(sp.exp(g*u)-1))
d=res(F)-(Fp*res(u)+Fp*(1-Fp)*(g*(u.diff(x)**2+u.diff(y)**2)-Q(gr(u),gr(u))))
print('1a',sp.simplify(d)==0)
W=sp.Function('W')(x,y); e=sp.symbols('e',positive=True)
V=sp.log(y-e)/q22+sp.log(W)/g
rhs=(lap(W)+2/(y-e)*(W.diff(y)+q12/q22*W.diff(x)))/(g*W)+(Q(gr(W),gr(W))/g-W.diff(x)**2-W.diff(y)**2)/(g*W**2)
print('1b',sp.simplify(res(V)-rhs)==0)

# 2 ---------------------------------------------------------------
def kap(A):
    l=np.linalg.eigvalsh(A); return brentq(lambda k:(1+k*l[0])*(1+k*l[1])-4,0,10/l[0])
def phase(A,k,t):
    F0=lambda w:np.array([np.cos(w),np.sin(w)])@A@np.array([np.cos(w),np.sin(w)])
    return solve_ivp(lambda t,p:[1+k*F0(p[0])],(0,np.pi),[-np.pi/2],t_eval=t,rtol=1e-11,atol=1e-12).y[0]
for A in (np.diag([1.,2.]),np.array([[1.,.6],[.6,2.5]]),np.diag([5.,.3])):
    k=kap(A); print('2 kappa=%.6f  psi(pi)-3pi/2=%.1e'%(k,phase(A,k,[np.pi])[-1]-1.5*np.pi))

# 3 ---------------------------------------------------------------
def pol(A,t):   # matrix in the frame (e_s,e_theta)=(-e_r,e_theta)
    er=np.array([np.cos(t),np.sin(t)]); et=np.array([-np.sin(t),np.cos(t)])
    return er@A@er, -er@A@et, et@A@et
A=np.array([[1.,.4],[.4,2.]]); k=kap(A); L=np.linalg.eigvalsh(A)
th=np.concatenate([np.geomspace(1e-7,.3,150),np.linspace(.3,np.pi-.3,60)[1:-1],np.pi-np.geomspace(1e-7,.3,150)[::-1]])
psi=phase(A,k,th); dphi=k*np.tan(th-psi)
b=A[1,1]
from scipy.interpolate import CubicSpline
reg=dphi-1/(b*np.tan(th)); sp_=CubicSpline(th,reg); phi=np.log(np.sin(th))/b+np.array([sp_.integrate(np.pi/2,t) for t in th])
B=lambda s,t:A*(1+.5*np.exp(-s)*np.cos(3*t))       # a perturbation of size O(e^{-s})
mu,La=.5*L[0],1.5*L[1]; gam=min(mu/2,1/(2*k)); lam=min(mu/2,1/k); K=40/(mu-lam)
worst=[-np.inf,np.inf]
for s in np.linspace(6,40,60):
    for t,ph,dp in zip(th,phi,dphi):
        U=k*s+ph; g2=k*k+dp*dp; qq=lambda M:(lambda m:m[0]*k*k+2*m[1]*k*dp+m[2]*dp*dp)(pol(M,t))
        q0,q1=qq(A),qq(B(s,t))
        fp=1/(1+np.exp(-gam*U)); r=(gam*fp*(1-fp)*g2-fp*q0+fp*fp*q1)/(g2*fp*(1-fp)); worst[0]=max(worst[0],r)
        G=K*np.exp(-lam*U); fp=1+G; r=(-lam*G*g2-fp*q0+fp*fp*q1)/(g2*G*fp); worst[1]=min(worst[1],r)
print('3 max normalised residual of Z_+ (want <0): %.3f ; min of Z_- (want >0): %.3f'%tuple(worst))

# 4 ---------------------------------------------------------------
def solve(A,end,Smax=6.,ns=181,nt=121):
    s=np.linspace(0,Smax,ns); z=np.linspace(-1,1,nt); c=5.5
    t=np.pi*(1+np.tanh(c*z)/np.tanh(c))/2; t[0]=0;t[-1]=np.pi
    hs=s[1]-s[0]; u=np.zeros((ns,nt)); u[-1]=end(t); u[-1,0]=u[-1,-1]=0
    idx=np.arange(ns*nt).reshape(ns,nt); I=idx[1:-1,1:-1].ravel()
    hl=np.tile(t[1:-1]-t[:-2],ns-2); hr=np.tile(t[2:]-t[1:-1],ns-2)
    Ds=S.csr_matrix((np.r_[np.full(I.size,.5/hs),np.full(I.size,-.5/hs)],(np.r_[np.arange(I.size),np.arange(I.size)],np.r_[I+nt,I-nt])),(I.size,ns*nt))
    r=np.arange(I.size)
    Dss=S.csr_matrix((np.r_[np.ones(I.size),-2*np.ones(I.size),np.ones(I.size)]/hs**2,(np.r_[r,r,r],np.r_[I+nt,I,I-nt])),(I.size,ns*nt))
    Dt=S.csr_matrix((np.r_[hl/hr/(hl+hr),(hr-hl)/(hl*hr),-hr/hl/(hl+hr)],(np.r_[r,r,r],np.r_[I+1,I,I-1])),(I.size,ns*nt))
    Dtt=S.csr_matrix((np.r_[2/hr/(hl+hr),-2/(hl*hr),2/hl/(hl+hr)],(np.r_[r,r,r],np.r_[I+1,I,I-1])),(I.size,ns*nt))
    T=np.tile(t[1:-1],ns-2); SS=np.repeat(s[1:-1],nt-2); m=1+.5*np.exp(-SS)*np.cos(3*T)
    er=np.array([np.cos(T),np.sin(T)]); et=np.array([-np.sin(T),np.cos(T)])
    qss=np.einsum('in,ij,jn->n',er,A,er)*m; qst=-np.einsum('in,ij,jn->n',er,A,et)*m; qtt=np.einsum('in,ij,jn->n',et,A,et)*m
    full=u[-1].copy(); lapl=(Dss+Dtt)
    v=np.zeros(ns*nt)
    for tau in np.linspace(.1,1,10):           # continuation in the data
        v[idx[-1]]=tau*full
        for _ in range(40):
            p,q=Ds@v,Dt@v; R=lapl@v+qss*p*p+2*qst*p*q+qtt*q*q
            J=(lapl+S.diags(2*(qss*p+qst*q))@Ds+S.diags(2*(qst*p+qtt*q))@Dt).tocsr()[:,I]
            dl=sla.spsolve(J.tocsc(),-R); st=min(1,2/max(1e-9,abs(dl).max())); v[I]+=st*dl
            if abs(dl).max()<1e-9: break
    return s,t,v.reshape(ns,nt),abs(dl).max()
A=np.diag([1.,2.]); k=kap(A); print('4 kappa =',round(k,5))
sol=[]
for e in (lambda t:4.2*np.sin(t)**.2*(1+.15*np.cos(t)),lambda t:5*np.sin(t)**.2*(1+.3*np.sin(5*t))):
    s,t,v,err=solve(A,e); m=np.argmin(abs(t-np.pi/2)); sol.append(v)
    print('  Newton err %.0e, u_s at mid-angle for s=1,2,3,4,5:'%err,[round(float((v[i+1,m]-v[i-1,m])/(s[i+1]-s[i-1])),4) for i in (30,60,90,120,150)])
w=sol[0]-sol[1]
for i in (30,60,90,120,150):
    j=(t>.3)&(t<np.pi-.3); print('  s=%.0f w(mid)=%.4f  range over middle angles [%.4f,%.4f]  min over slice %.1e'%(s[i],w[i,m],w[i,j].min(),w[i,j].max(),w[i].min()))
