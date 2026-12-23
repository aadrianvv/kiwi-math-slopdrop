# n=3 : truncated Newton in 50-digit arithmetic, unknown radial function R(s)=1+r0+eps P3(s)+sum_{l odd !=3} r_l P_l(s); equations: odd Legendre coefficients of A(theta)=0
import numpy as np, gmpy2, sys, time
from gmpy2 import mpfr
gmpy2.get_context().precision=180
sq=np.frompyfunc(gmpy2.sqrt,1,1); cs=np.frompyfunc(gmpy2.cos,1,1); sn=np.frompyfunc(gmpy2.sin,1,1)
pi=gmpy2.const_pi(); h=gmpy2.sqrt(mpfr(3)/5)
def leg(s,L):
    P=[s*0+mpfr(1),s]; D=[s*0,s*0+mpfr(1)]
    for l in range(1,L):
        P.append(((2*l+1)*s*P[l]-l*P[l-1])/(l+1)); D.append(D[l-1]+(2*l+1)*P[l])
    return P,D
def gauss(n):
    x=np.array([gmpy2.cos(pi*(4*i+3)/(4*n+2)) for i in range(n)],dtype=object)
    for _ in range(8):
        P,D=leg(x,n); x=x-P[n]/D[n]
    P,D=leg(x,n); return x,2/((1-x*x)*D[n]**2)
def solve(A,b):
    A=A.copy();b=b.copy();n=len(b)
    for i in range(n):
        p=i+max(range(n-i),key=lambda j:abs(A[i+j,i])); A[[i,p]]=A[[p,i]]; b[[i,p]]=b[[p,i]]
        for j in range(i+1,n):
            f=A[j,i]/A[i,i]
            if f!=0: A[j,i:]-=f*A[i,i:]; b[j]-=f*b[i]
    x=b*0
    for i in range(n-1,-1,-1): x[i]=(b[i]-(A[i,i+1:]*x[i+1:]).sum())/A[i,i]
    return x
def section(c,ct,nphi,L,jac=True):   # section area at height h, direction (ct,st): polar coordinates in the plane
    st=sq(1-ct*ct); ph=np.array([pi*(2*i+1)/(2*nphi) for i in range(nphi)],dtype=object); cp=cs(ph)
    rho=np.full((len(ct),nphi),gmpy2.sqrt(1-h*h),dtype=object)
    for it in range(60):
        r=sq(rho*rho+h*h); x1=h*ct[:,None]-rho*cp[None,:]*st[:,None]; s=x1/r
        P,D=leg(s,L); R=sum(c[l]*P[l] for l in range(L+1) if c[l]!=0); R1=sum(c[l]*D[l] for l in range(L+1) if c[l]!=0)
        ds=(-cp[None,:]*st[:,None])/r-x1*rho/r**3
        g=r-R; gp=rho/r-R1*ds; d=g/gp; rho=rho-d
        if max(abs(d).ravel())<mpfr(10)**-48: break
    area=(rho*rho).sum(1)*pi/nphi
    J=[ (2*rho/gp*P[l]).sum(1)*pi/nphi for l in range(L+1)] if jac else None
    return area,J
def body(eps,L,verbose=False):
    nt=2*L+10; X,W=gauss(nt); PX,_=leg(X,L); nphi=L+20
    c=np.array([mpfr(0)]*(L+1),dtype=object); c[0]=mpfr(1); c[3]=mpfr(eps); un=[0]+[l for l in range(1,L+1,2) if l!=3]; eq=list(range(1,L+1,2))
    for it in range(12):
        A,J=section(c,X,nphi,L)
        F=np.array([(W*A*PX[l]).sum()*(2*l+1)/2 for l in eq],dtype=object)
        M=np.array([[(W*J[u]*PX[l]).sum()*(2*l+1)/2 for u in un] for l in eq],dtype=object)
        d=solve(M,-F); c[un]=c[un]+d; m=max(abs(d))
        if verbose: print("   it",it,"%.2e %.2e"%(max(abs(F)),m))
        if m<mpfr(10)**-42: break
    return c
def area_slices(c,ct,L,N=160):   # independent quadrature: slices of the plane section, half-width t(s), Chebyshev 2nd kind
    st=gmpy2.sqrt(1-ct*ct)
    def R(s): 
        P,_=leg(np.array([s],dtype=object),L); return sum(c[l]*P[l][0] for l in range(L+1))
    def end(sg):
        s=sg*gmpy2.sqrt(1-h*h); 
        f=lambda s:gmpy2.sqrt(h*h+s*s)-R((h*ct-s*st)/gmpy2.sqrt(h*h+s*s))
        s0,s1=s,s*mpfr('1.001'); f0,f1=f(s0),f(s1)
        while abs(s1-s0)>mpfr(10)**-45 and f1!=f0: s0,s1,f0=s1,s1-f1*(s1-s0)/(f1-f0),f1; f1=f(s1)
        return s1
    a,b=end(-1),end(1); y=np.array([gmpy2.cos(pi*k/(N+1)) for k in range(1,N+1)],dtype=object); w=np.array([pi/(N+1)*gmpy2.sin(pi*k/(N+1))**2 for k in range(1,N+1)],dtype=object)
    s=(a+b)/2+(b-a)/2*y; x1=h*ct-s*st; t2=1-h*h-s*s+0*s; t2=np.array([max(v,mpfr('1e-6')) for v in t2],dtype=object)
    # solve r2:=|x|^2 = R(x1/|x|)^2 by Newton in r
    r=sq(h*h+s*s+t2)
    for _ in range(12):
        P,D=leg(x1/r,L); g=r-sum(c[l]*P[l] for l in range(L+1)); gp=1+sum(c[l]*D[l] for l in range(L+1))*x1/r**2; r=r-g/gp
    t=sq(r*r-h*h-s*s)
    return (w*2*t/sq(1-y*y)).sum()*(b-a)/2
if __name__=="__main__":
    for eps in ('0.01','0.005'):
        for L in (7,13,19,25,31,43):
            t0=time.time(); c=body(eps,L)
            angs=[mpfr(k)/11 for k in range(1,11,2)]
            res=max(abs(area_slices(c,t,L)-area_slices(c,-t,L)) for t in angs)
            print("eps",eps,"L",L,"r0-1 %.6e r1 %.4e r5 %.4e r7 %.4e last %.2e | residual A(h)-A(-h) %.2e"%(c[0]-1,c[1],c[5],c[7],c[L if L%2 else L-1],res),"%.0fs"%(time.time()-t0),flush=True)
        if L==43: print("  odd coefficients:",["%d:%.1e"%(l,c[l]) for l in range(1,44,2)])
