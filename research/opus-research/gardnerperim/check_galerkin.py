"""Floating-point cross-check (NOT part of the proof) of the 2x2 reduction of PROOF.md, Section 6.
Body A_a K' with a flat equatorial zone (function flat).  Prints, for several a,
  - c^2*det Delta/Delta_11^2 from the 2x2 reduction,
  - sign of det of the truncated matrix of R^{-1}T_B in azimuthal mode 4 (sizes 60..180).
Expected: 2x2 value negative for a<=12 and positive for a>=14; matrix sign +1 at a=10 and
-1 at a=16 once the size is large enough (>=140).
Usage: python check_galerkin.py   (a few minutes)"""
import numpy as np, check_sign as cs
from numpy.polynomial.legendre import leggauss
from scipy.integrate import cumulative_simpson
from scipy.interpolate import make_interp_spline
m=4
def Pn(x,N):
    # normalized (int_{-1}^1 =1... const) P_l^m l=m..; return even l-m
    x=np.asarray(x); c=1.
    p0=(1-x*x)**(m/2)*np.sqrt(np.prod([(2*k+1)/(2*k) for k in range(1,m+1)])/2); out=[p0]; p1=x*np.sqrt(2*m+3)*p0; a,b=p0,p1
    for l in range(m+2,m+2*N):
        A=np.sqrt((4*l*l-1)/(l*l-m*m)); Bc=np.sqrt(((l-1)**2-m*m)/(4*(l-1)**2-1))
        a,b=b,A*(x*b-Bc*a)
        if (l-m)%2==0: out.append(b)
    return np.array(out[:N])
def matrix(f,c,N,nq):
    x,w=leggauss(nq); s=(x+1)/2; w=w/2; P=Pn(s,N); M=np.zeros((N,N))
    for i in range(nq):
        b=np.sqrt(1-s[i]**2); xx,sn,dth=cs.nodes(np.arcsinh(max(np.sqrt(c)*b,1e-3))); t=b*sn
        k=cs.kern(f,c,s[i],t,(b*xx)**2)*dth
        M+=w[i]*np.outer(P[:,i],Pn(t,N)@k)
    ls=m+2*np.arange(N); from math import lgamma
    mu=np.array([np.exp(lgamma(l+1)-2*lgamma(l/2+1)-l*np.log(2)) for l in ls])
    return ((-1.)**(ls//2)*mu**-.5)[:,None]*M*mu**-.5
def flat(m0):
    g=np.linspace(0,np.pi/2,8001); mu=m0+1.2/(1+np.exp(-(g-.75)/.08))
    A=cumulative_simpson(np.sin(g)*mu,x=g,initial=0); B=cumulative_simpson(np.cos(g)*mu,x=g,initial=0)
    q=np.cos(g)*(A[-1]-A)+np.sin(g)*B; p=-np.sin(g)*(A[-1]-A)+np.cos(g)*B; z=q[0]
    S=make_interp_spline(g,np.array([q/z,p/z,(mu-q)/z]).T,k=5)
    return lambda o:(lambda v:(v[...,0],v[...,1],v[...,2]))(S(o))
T0=cs.T0; xg,wg=cs.xg,cs.wg
def nul(ker,rc,K=48):
    u0=np.arcsinh(rc*T0); B=lambda t: np.cos(2*np.arange(K)*np.arccos(np.clip(np.arcsinh(rc*t)/u0,0,1))[...,None])
    A=[]
    for uu in np.cos((np.arange(3*K)+.5)*np.pi/(6*K)):
        b=np.sinh(uu*u0)/rc; x,sn,dth=cs.nodes(np.arcsinh(max(rc*b,1e-3))); t=b*sn
        w=ker(np.sqrt(1-b*b),t,(b*x)**2)*dth; A.append((w@B(t))/np.abs(w).sum())
    S,Vt=np.linalg.svd(np.array(A))[1:]; N=Vt[-2:]
    k=2*np.arange(K); sg=(-1.)**np.arange(K); J=np.array([sg,-sg*k*k/u0**2]); N=np.linalg.solve(J@N.T,np.eye(2)).T@N
    return (lambda t:B(t)@N.T),S[-2]/S[0]
def D2(f,c):
    q,p,q2=f(np.array(np.pi/2)); rp=np.sqrt(c)*float((q+q2)/q)
    ps,r0=nul(lambda h,s,e: cs.kern(f,c,s,h*np.ones_like(s),e),rp)
    pt,r1=nul(lambda h,t,e: cs.kern(f,c,h,t,e),np.sqrt(c))
    rc=max(rp,np.sqrt(c));u0=np.arcsinh(rc*T0); s=np.sinh(xg*u0)/rc; ws=wg*np.cosh(xg*u0)*u0/rc; Ps=ps(s); D=np.zeros((2,2)); u1=np.arcsinh(np.sqrt(c)*T0)
    for i in range(len(xg)):
        B=np.sqrt(1-s[i]**2); th1=np.arcsin(min(1,T0/B)); tt=th1*np.sinh(u1*xg)/np.sinh(u1); dth=th1*u1*np.cosh(u1*xg)/np.sinh(u1)*wg
        t=B*np.sin(tt); D+=ws[i]*np.outer(Ps[i],(cs.kern(f,c,s[i],t,(B*np.cos(tt))**2)*dth)@pt(t))
    return D,r0,r1
if __name__=="__main__":
    f=flat(.1)
    for a in (4,8,10,12,14,16,20):
        c=a*a-1.; D,r0,r1=D2(f,c); print("2x2   a=%d  %+.4e"%(a,np.linalg.det(D)/D[0,0]**2*c*c),flush=True)
    x,w=leggauss(400); cs.xg=(x+1)/2; cs.wg=w/2
    for a in (10,16):
        for N in (60,100,140,180):
            M=matrix(f,a*a-1.,N,400); print("matrix a=%d size=%d sign %+d  smallest singular value %.2e"%(a,N,np.linalg.slogdet(M)[0],np.linalg.svd(M,compute_uv=False)[-1]),flush=True)
