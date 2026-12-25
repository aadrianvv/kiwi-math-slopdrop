"""Floating-point illustration (not part of the proof) of Proposition 3 of PROOF.md for p = 2, squared semiaxes
A = (1, 1.7) (so r0 = 1, delta = 0.7).  Solves the mode system (1.2) inside r < 1 by finite differences and outside
by RK4, in the basis exp(i k theta), and prints for each (n, lambda, zeta) and each A the number
   log( sum_k |c_k/c_n| |u_k(r)| |y|^k ) - n log(A) ,   r^2 = |y|^2 = A   (so |(x,z)| ~ A),
together with  sqrt(A|lambda|)+A|zeta| ;  the claim is  excess <= C n + C log(A) (sqrt(A|lambda|)+A|zeta|),
i.e. the leading power of A is n and not a larger multiple of n."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
d1=0.0; d2=0.7
def coef(r):
    D1=r*r+d1; D2=r*r+d2; return D1,D2,r*r/D1,r*r/D2
def modes(n,ext): return np.arange(-(n+ext),n+ext+1,2)
def mats(r,ks,lam,z):
    D1,D2,b1,b2=coef(r); K=len(ks)
    diag=r*r/(D1*D2)*ks**2+lam*(b1+b2)/2-z*z*r*r
    A=np.diag(diag.astype(complex))
    for a in range(K):
        for s,c in ((1,1),(-1,-1)):
            if 0<=a+s<K:      # from mode ks[a] to ks[a+s]=ks[a]+2s
                k=ks[a]
                A[a+s,a]+=lam*(b1-b2)/4 -2j*z*(b2-b1)/2*(s*k/2+0.5)
    return A
def WW(r): return np.sqrt((r*r+d1)*(r*r+d2))/r
def run(n,lam,z,As,ext):
    ks=modes(n,ext); K=len(ks); J=240; h=1.0/J
    r=np.linspace(0,1,J+1)
    # m*=1: solve on (-1,1): u(-r,theta) = u(r, pi-theta): use full line with coefficients even in r
    R=np.linspace(-1,1,2*J+1); N=len(R); L=sp.lil_matrix((N*K,N*K),dtype=complex); rhs=np.zeros(N*K,complex)
    i0=list(ks).index(n)
    W=lambda x: np.sqrt(x*x+d2)
    blocks=[]
    for a,x in enumerate(R):
        if a in(0,N-1):
            for q in range(K): L[a*K+q,a*K+q]=1
            if a==N-1: rhs[a*K+i0]=1
            else: rhs[a*K+list(ks).index(-n)]=(-1)**n   # theta -> pi-theta
            continue
        wp=W(x+h/2)/W(x)/h**2; wm=W(x-h/2)/W(x)/h**2
        # at r->0 use exact limits (b1=1,b2=r^2/(r^2+d2), r^2/(D1D2)=1/(r^2+d2))
        b1=1.0; b2=x*x/(x*x+d2); A=np.zeros((K,K),complex)
        for q in range(K):
            k=ks[q]; A[q,q]=k*k/(x*x+d2)+lam*(b1+b2)/2-z*z*x*x
            for s in(1,-1):
                if 0<=q+s<K: A[q+s,q]+=lam*(b1-b2)/4-2j*z*(b2-b1)/2*(s*k/2+0.5)
        for q in range(K):
            L[a*K+q,(a+1)*K+q]=wp; L[a*K+q,(a-1)*K+q]=wm
            for q2 in(q-1,q,q+1):
                if 0<=q2<K: L[a*K+q,a*K+q2]=-A[q,q2]-(wp+wm if q2==q else 0)
    u=sl.spsolve(L.tocsc(),rhs).reshape(N,K)
    y=u[-1].copy(); yp=(3*u[-1]-4*u[-2]+u[-3])/(2*h)
    out=[]; x=1.0
    c={0:1.0,1:1.0}
    for m in range(0,n+ext+1): c[m+2]=-c[m]*(lam-1j*z*(2*m+2))/((2*m+2)*(2*m+4))
    def f(x,y,yp):
        dW=x/(x*x+d2); return yp, -dW*yp+mats(x,ks,lam,z)@y
    for A in As:
        T=np.sqrt(A); st=int(np.ceil((T-x)*400*max(1,(n+ext)/40)/max(1,1)))
        hh=(T-x)/st
        for _ in range(st):
            k1=f(x,y,yp);k2=f(x+hh/2,y+hh/2*k1[0],yp+hh/2*k1[1]);k3=f(x+hh/2,y+hh/2*k2[0],yp+hh/2*k2[1]);k4=f(x+hh,y+hh*k3[0],yp+hh*k3[1])
            y=y+hh/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); yp=yp+hh/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); x+=hh
        s=sum(abs(c[abs(k)]/c[n])*abs(y[q])*T**abs(k) for q,k in enumerate(ks))
        out.append((A,np.log(s)-n*np.log(A),np.sqrt(A*abs(lam))+A*abs(z)))
    return out
for n,lam,z in ((10,4*np.exp(2j),0.1),(20,6*np.exp(2j),0.1),(30,9*np.exp(2j),0.1),(20,40*np.exp(2j),0.5)):
    print("n=%d |lam|=%.0f |zeta|=%.1f: "%(n,abs(lam),z)+"  ".join("A=%g: excess %.1f, scale %.1f"%t for t in run(n,lam,z,(4,9,16,36),16)),flush=True)
