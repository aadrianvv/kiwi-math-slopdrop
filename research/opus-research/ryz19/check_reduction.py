"""Floating-point checks (not used in the proof):
(C) L Q - E D is O(k^-2) columnwise   (D) kappa'(cos m x) = -lambda (n-4) m cot(a)/4 (chord-parametrised variation, q=const); the formula is for even m only, for odd m the derivative is 0"""
import numpy as np
from check_operator import Z
from check_kernel import Body,bker
def coef2(F,N):
    x=2*np.pi*(np.arange(N)+.5)/N; X,U=np.meshgrid(x,x,indexing='ij');V=F(X,U)
    p=np.arange(N//2);C=np.cos(np.outer(p,x))*2/N;C[0]/=2
    return C@V@C.T
def lplus(B,a,n,N):
    # l_+(x)=(d_x log b)(x,x+a) by complex-step-free centred high order difference
    x=2*np.pi*(np.arange(N)+.5)/N;u=x+a;h=1e-3
    # move off the removable singularity: average over circle of analytic function: use u=x+a+i0 small shift via real offset symmetric average
    def L(xx,uu): return np.log(bker(B,xx,uu,a,n))
    out=0
    for eta,wt in ((.03,1.5),(-.03,0),(.06,-.6),(.09,.1)):
        if wt==0: continue
        out=out+wt*.5*(D(L,x,u+eta,h)+D(L,x,u-eta,h))
    return x,out
def D(L,x,u,h): return (8*(L(x+h,u)-L(x-h,u))-(L(x+2*h,u)-L(x-2*h,u)))/(12*h)
def run(n):
    lam=(n-2)/2;a=np.arccos(np.sqrt(3/(n+2)))
    B=Body([1,.01,.02,.03,-.01],[0,.02,.01,-.01])
    N=64;b=coef2(lambda x,u:bker(B,x,u,a,n),N)
    x=2*np.pi*(np.arange(N)+.5)/N; four=lambda f:np.array([np.mean(f*np.exp(-1j*m*x)) for m in range(-20,21)]);ms=np.arange(-20,21)
    ev=lambda c,y:np.real_if_close(np.exp(1j*np.outer(y,ms))@c,tol=1e8)
    pp=np.arange(N//2)
    bval=lambda y,z:np.einsum('ip,pq,iq->i',np.cos(np.outer(y,pp)),b,np.cos(np.outer(z,pp)))
    bx=lambda y,z:np.einsum('ip,pq,iq->i',-pp*np.sin(np.outer(y,pp)),b,np.cos(np.outer(z,pp)))
    bp,bm=bval(x,x+a),bval(x,x-a);lp,lm=bx(x,x+a)/bp,bx(x,x-a)/bm
    div=2j*np.sin(ms*a);div[20]=1
    c=four(np.log(bm)-np.log(bp));mean0=c[20];c=c/div;c[20]=0;v=lambda y:np.exp(ev(c,y))
    # r from asymptotics of Z_l: r=lam(lam-1)cot(a)/2
    r=lam*(lam-1)/np.tan(a)/2
    kap=r-lam*np.mean(lp)
    rhs=-2*r+2*kap+lam*(lp-lm);c2=four(rhs);m2=c2[20];c2=c2/div;c2[20]=0;qh=lambda y:ev(c2,y)
    e=bp*v(x+a);s=qh(x+a)+r-kap-lam*lp
    M=170;l=np.arange(M);k=l+lam
    G=np.zeros((M,M))
    for j in range(M-1): G[j+1,j]=(k[j]+lam)/(2*k[j]);G[j,j+1]=(k[j+1]-lam)/(2*k[j+1])
    A=[np.eye(M),G]
    for p in range(2,16):A.append(2*G@A[-1]-A[-2])
    Zl=Z(l,lam,np.cos(a));T=sum(b[p,q]*A[p]@np.diag(Zl)@A[q] for p in range(16) for q in range(16) if abs(b[p,q])>1e-15)
    phi=k*a-np.pi*lam/2
    # constant c: Z_l ~ c k^-lam 2 cos(phi)
    from scipy.special import gamma
    cc=gamma(2*lam)/gamma(lam)/(2*np.sin(a))**lam
    L=T@np.diag(k**lam)/cc
    ce=four(e);ces=four(e*s);cv=four(v(x));cvq=four(v(x)*qh(x))
    mat=lambda c0,c1:np.array([[ (c0[j-i0+20]+1j*c1[j-i0+20]/k[i0]) if abs(j-i0)<=20 else 0 for i0 in range(M)] for j in range(M)])
    Q=mat(cv,cvq);E=mat(ce,ces)
    d=Zl*k**lam/cc-2*(kap-r)*np.sin(phi)/k
    R=L@Q-E@np.diag(d)
    col=np.abs(R).sum(0)*k**2
    print("(C) n",n,"kappa-r=%.5f"%(kap-r),"means",abs(mean0),abs(m2),"k^2|R| at l=10,20,40,80,120:",np.round(col[[10,20,40,80,120]],4), " |LQ-E D| without kappa/q-terms:",np.round((np.abs(L@mat(cv,0*cv)-mat(ce,0*ce)@np.diag(Zl*k**lam/cc)).sum(0)*k**2)[[10,40,120]],3))
    for m in (2,4,5):
        def kp(t):
            f=np.zeros(m+1);f[0]=1;f[m]=t;w=np.zeros(m+1);w[m]=t/np.tan(a)/np.tan(m*a)
            bb=coef2(lambda x,u:bker(Body(f,w),x,u,a,n),N)
            bb1=np.einsum('ip,pq,iq->i',np.cos(np.outer(x,pp)),bb,np.cos(np.outer(x+a,pp)));bb2=np.einsum('ip,pq,iq->i',-pp*np.sin(np.outer(x,pp)),bb,np.cos(np.outer(x+a,pp)))
            return -lam*np.mean(bb2/bb1)
        print("   (D) m",m,"numerical",(kp(1e-4)-kp(-1e-4))/2e-4,"formula",-lam*(n-4)*m/np.tan(a)/4)
for n in (3,5,6,7): run(n)
