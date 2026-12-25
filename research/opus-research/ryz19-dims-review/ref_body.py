"""Floating point illustration (NOT a proof): truncated Newton for Question 19 with resonance degree L=p>3 in new dimensions.
Body of revolution with radial function R(c)=1+r0+eps*Z_L(c)+sum_{odd l<=Lam, l!=L} r_l Z_l(c), c=xi_1.  Section volume at height h in direction
nu_theta: A=(1/(n-1)) int rho^{n-1} dw(omega), t=cos(phi), weight (1-t^2)^{(n-4)/2}; rho solves rho^2+h^2=R(c)^2, c=(h cos th + rho sin th t)/sqrt(rho^2+h^2).
Unknowns r0 and r_l; equations: odd Z-coefficients up to Lam of theta -> A vanish.  Residual on an independent grid / finer quadrature."""
import numpy as np, sys
from numpy.polynomial.legendre import leggauss
LD=np.longdouble
def Z(n,l,x):
    out=[np.ones_like(x),x.copy()]
    for k in range(1,l+1): out.append(((2*k+n-2)*x*out[-1]-k*out[-2])/LD(k+n-2))
    return np.array(out[:l+1])
def refine(n,l):  # zeros of Z_l to long double
    j=np.arange(1,l); b=np.sqrt(j*(j+n-3)/((2*j+n-2)*(2*j+n-4.))); x=np.linalg.eigvalsh(np.diag(b,1)+np.diag(b,-1)).astype(LD)
    for _ in range(4):
        z=Z(n,l+1,x); d=LD(l)*(l+n-2)/((2*l+n-2))*(z[l-1]-z[l+1])/(1-x*x); x=x-z[l]/d
    return x
def quad(n,N):    # phi-midpoint/Gauss: substitute t=cos phi, weight sin^{n-3}(phi) d phi, periodic analytic if n odd or even -> trapezoid on full circle for odd n-3 even; use Gauss-Gegenbauer
    lam=(n-3)/2; x=refine(n-1,N) if n>3 else None
    if n==3:
        k=np.arange(N); return np.cos(np.pi*LD(1)*(2*k+1)/(2*N)) if False else np.cos(LD('3.14159265358979323846')*(2*k+1)/(2*N)), np.full(N,LD(1)/N)
    z=Z(n-1,N+1,x); w=(1-x*x)/(z[N-1])**2; return x,w/w.sum()
def section(n,h,c0,r,ls,t,w,eps,L,jac=True):
    # c0=cos theta array; returns normalised A and jacobian wrt r (coeffs of Z_ls)
    s0=np.sqrt(1-c0*c0); lm=max(max(ls),L); D=np.array(ls)
    rho=np.full((len(c0),len(t)),np.sqrt(1-h*h),dtype=LD)
    def Rf(c):
        z=Z(n,lm+1,c); val=1+eps*z[L]; dv=np.zeros_like(c)
        dz=lambda l:0*c if l==0 else LD(l)*(l+n-2)/LD(2*l+n-2)*(z[l-1]-z[l+1])/(1-c*c)
        dv=eps*dz(L)
        for i,l in enumerate(ls): val=val+r[i]*z[l]; dv=dv+r[i]*dz(l)
        return val,dv,z
    for it in range(12):
        q=np.sqrt(rho**2+h*h); c=(h*c0[:,None]+rho*s0[:,None]*t[None,:])/q
        v,dv,z=Rf(c); dc=s0[:,None]*t[None,:]/q-c*rho/q**2
        g=rho**2+h*h-v*v; dg=2*rho-2*v*dv*dc; st=g/dg; rho=rho-st
        if abs(st).max()<1e-18: break
    q=np.sqrt(rho**2+h*h); c=(h*c0[:,None]+rho*s0[:,None]*t[None,:])/q; v,dv,z=Rf(c); dc=s0[:,None]*t[None,:]/q-c*rho/q**2; dg=2*rho-2*v*dv*dc
    A=(rho**(n-1))@w/(1-h*h)**(LD(n-1)/2)
    if not jac: return A
    J=np.array([((n-1)*rho**(n-2)*(2*v*z[l]/dg))@w for l in ls]).T/(1-h*h)**(LD(n-1)/2)
    return A,J
def solve(n,L,idx,eps,Lam):
    x=refine(n,L); h=x[x>1e-9][idx]
    ls=[0]+[l for l in range(1,Lam+1,2) if l!=L]; rows=list(range(1,Lam+1,2)); eps=LD(eps)
    N=Lam+20; g=refine(n,N); zz=Z(n,N+1,g); gw=(1-g*g)/zz[N-1]**2; gw/=gw.sum()
    t,w=quad(n,Lam+25); r=np.zeros(len(ls),dtype=LD); B=np.array([zz[l]*gw/((zz[l]**2)@gw) for l in rows])
    for it in range(14):
        A,J=section(n,h,g,r,ls,t,w,eps,L); F=B@A; JJ=(B@J)
        # row L has size eps: scale it, solve in double, iterate
        sc=np.array([1/float(eps) if l==L else 1. for l in rows]); d=np.linalg.solve((JJ*sc[:,None]).astype(float),(F*sc).astype(float)); r=r-d.astype(LD)
        if abs(d).max()<1e-19: break
    c=np.cos(np.linspace(LD(.05),LD(1.52),23)); t2,w2=quad(n,2*Lam+51)
    res=abs(section(n,h,c,r,ls,t2,w2,eps,L,False)-section(n,h,-c,r,ls,t2,w2,eps,L,False)).max()
    base=abs(section(n,h,c,0*r,ls,t2,w2,eps,L,False)-section(n,h,-c,0*r,ls,t2,w2,eps,L,False)).max()
    return h,res,base,r,ls,it
if __name__=="__main__":
    for n,L in ((3,3),(5,5),(7,7),(8,5),(10,5),(11,11),(16,11),(32,17)):
        nz=(L-1)//2
        for idx in sorted({0,nz-1}):
            for eps in ((.01,.003) if L<11 else (.002,)):
                o=[]
                for Lam in (L+2,L+8,L+16,L+28):
                    h,res,base,r,ls,it=solve(n,L,idx,eps,Lam); o.append(f"{Lam}:{float(res):.1e}")
                print(f"n={n} L={L} h={float(h):.6f} eps={eps}: max|A(h)-A(-h)| first-order body {float(base):.1e}; truncation:residual",", ".join(o),f"; r0/eps^2={float(r[0]/LD(eps)**2):.4f}, last coeff {float(abs(r[-1])):.1e}",flush=True)
