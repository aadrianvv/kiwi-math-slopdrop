"""Elliptic paraboloid x line in R^4: q = x1^2 + x2^2/A2 - 2z - 1 (A1=1, A2=1.7, simple smallest axis) and round (A2=1).
Double contour evaluated with a Chebyshev collocation of the coupled transverse system (own code, p=2, exponentials e^{im th}).
Data x1 t, i.e. Y=cos th (n=1), k=0, kap=1, and data t^2 (n=0,k=0,kap=2); compared with the exact polynomial solution."""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, sympy as sp, math
from t2_poly import fischer
from t3_parabola_line import moments
def cheb(N,lo,hi):
    j=np.arange(N+1); x=np.cos(np.pi*j/N); c=np.r_[2,np.ones(N-1),2]*(-1)**j
    X=np.tile(x,(N+1,1)).T; D=np.outer(c,1/c)/(X-X.T+np.eye(N+1)); D-=np.diag(D.sum(1))
    return (x+1)/2*(hi-lo)+lo, D*2/(hi-lo)
def radial(lam,ze,n,dl,ms,rs,Nr=26):
    """solve on [0,1] for coefficients u_m(r) of e^{im th}, m in ms, symmetrised data cos(n th); value at points rs.
    system: u''+W'/W u' - m^2 g u - lam (V u)_m + 2 i ze (X u)_m + ze^2 r^2 u=0, W=sqrt(r^2+dl) (or r if dl=0)"""
    r,D=cheb(Nr,0.,1.); D2=D@D; M=len(ms); n1=Nr+1; A=np.zeros((M*n1,M*n1),complex); rhs=np.zeros(M*n1,complex)
    d2=r*r+dl; b1=np.ones(n1); b2=np.where(d2>0,r*r/np.where(d2>0,d2,1),1.) if dl>0 else np.ones(n1)
    s=(b1+b2)/2; df=(b1-b2)/4
    for a,m in enumerate(ms):
        sl=slice(a*n1,(a+1)*n1)
        # multiply by d2:  d2 u'' + r u' (W'/W=r/d2 if dl>0) ; for dl=0: r^2u''+r u' - m^2 u
        A[sl,sl]=np.diag(d2)@D2+np.diag(r)@D+np.diag(-m*m-lam*s*d2+ze**2*r*r*d2)
        for mm,sgn in ((m-2,1),(m+2,-1)):     # source index mm contributes to m
            if mm in ms:
                b=ms.index(mm)
                # V: cos2 part  (b1-b2)/2 cos2th ; X=(b1-b2)(-1/2)(sin2th d_th+cos2th): e^{i mm th}-> coefficient
                co = (mm+1)/2 if sgn==1 else (1-mm)/2
                A[sl,slice(b*n1,(b+1)*n1)]+=np.diag(d2*(-lam*df+2j*ze*(b1-b2)*(-0.5)*co))
        # boundary rows: index 0 is r=1, index -1 is r=0
        A[a*n1,:]=0; A[a*n1,a*n1]=1; rhs[a*n1]=(0.5 if abs(m)==n else 0) if n else (1. if m==0 else 0)
    # parity at r=0 (rho: m -> (-1)^m e^{-im}): even part u'=0, odd part u=0
    for a,m in enumerate(ms):
        b=ms.index(-m); row=(a+1)*n1-1; A[row,:]=0; rhs[row]=0
        if dl==0: 
            if m==0: A[row,a*n1:(a+1)*n1]=D[-1]
            else: A[row,row]=1
            continue
        e=(-1)**m
        if m==0: A[row,a*n1:(a+1)*n1]=D[-1]
        elif m>0:      # even: (u_m+e u_-m)'=0
            A[row,a*n1:(a+1)*n1]=D[-1]; A[row,b*n1:(b+1)*n1]+=e*D[-1]
        else:          # odd: u_m - e u_-m=0
            A[row,row]=1; A[row,(b+1)*n1-1]-=e
    u=np.linalg.solve(A,rhs).reshape(M,n1)
    w=np.r_[.5,np.ones(Nr-1),.5]*(-1)**np.arange(n1); out=[]
    for x in rs:
        d=x-r
        out.append(u[:,np.argmin(abs(d))] if min(abs(d))<1e-14 else (u*(w/d)).sum(1)/(w/d).sum())
    return u,out
def phi(n,q,lam,ze):
    a,b,s,p=0,1+0j,1+0j,1.
    for k in range(1,120):
        a,b=b,-(lam*b+ze**2*a)/(4*k*(k+n)); p*=q; s+=b*p
    return s
def cn(n,lam,ze):
    c=1+0j
    for j in range(n%2,n,2): c*=-(lam-1j*ze*(2*j+2))/((2*j+2)*(2*j+4))
    return c
def run(dl,n,k,kap,pts,K,Zr,C1,mm=17,nz=14,Nr=26,ng=20):
    ms=[m for m in range(-mm,mm+1) if (m-n)%2==0]; La=C1*Zr*Zr
    th=2*np.pi/3; x,w=np.polynomial.legendre.leggauss(ng); N=[]
    for a in range(3):
        g=-th+(a+(x+1)/2)*2*th/3; l=La*np.exp(1j*g); N+=list(zip(l,1j*l*w*th/3))
    L=40*K/3
    for a in range(3):
        s=La+(a+(x+1)/2)*L
        for sg in (1,-1): N+=list(zip(s*np.exp(1j*sg*th),sg*np.exp(1j*sg*th)*w*L/2))
    mo=moments(n,k,kap,p=2); tot=np.zeros(len(pts),complex); rs=[]; Y=[]
    for (x1,x2,z,t) in pts:
        lo,hi=0.,30.
        for _ in range(200):
            m=(lo+hi)/2
            if (x1*x1/m if x1 else 0)+(x2*x2/(m+dl) if m+dl else 0)-m-2*z>0: lo=m
            else: hi=m
        r=math.sqrt((lo+hi)/2); rs.append(r); Y.append((x1/r,x2/math.sqrt(r*r+dl),t))
    for l,dw in N:
        E=np.exp(l/K)*dw/(2j*np.pi)
        for a in range(nz):
            ze=Zr*np.exp(2j*np.pi*(a+.5)/nz)
            _,U=radial(l,ze,n,dl,ms,rs,Nr); c0=cn(n,l,ze)
            co=sum(float(m)*ze**(-i)*sum((-l/K)**b/math.factorial(b) for b in range(j+1))*l**(-j-1) for j,i,m in mo)/nz*E/c0
            for q,(y1,y2,t) in enumerate(Y):
                s2=y1*y1+y2*y2; h=0
                for a2,m in enumerate(ms):
                    h+=U[q][a2]*cn(abs(m),l,ze)*phi(abs(m),s2,l,ze)*((y1+1j*y2)**m if m>=0 else (y1-1j*y2)**(-m))
                tot[q]+=co*h*np.exp(ze*t)
    return tot,rs
if __name__=="__main__":
    X=sp.symbols('x1 x2 z t')
    for dl in (0.7,0.0):
        for (n,k,kap,f) in ((1,0,1,X[0]*X[3]),(0,0,2,X[3]**2)):
            q=X[0]**2+X[1]**2/sp.nsimplify(1+dl)-2*X[2]-1; h=fischer(q,f,X,2)
            wall=lambda a,b,t:(a,b,(a*a+b*b/(1+dl)-1)/2,t)
            pts=[wall(.5,.4,.3),wall(-.3,.7,-.4),(.3,.25,.1,.2),(.2,.1,.5,.4)]
            for K,Zr,C1 in ((3.,1.5,2.),(4.,1.8,2.5)):
                T,rs=run(dl,n,k,kap,pts,K,Zr,C1)
                print("delta2=%.1f data %s K=%.0f |zeta|=%.1f r="%(dl,f,K,Zr),np.round(rs,3),"G=",np.round(T.real,8),"im %.0e"%abs(T.imag).max(),flush=True)
            print("    wall data",[round(float(f.subs(dict(zip(X,p)))),8) for p in pts[:2]],"poly",[round(float(h.subs(dict(zip(X,p)))),8) for p in pts],flush=True)
            # Laplacian of G by 4th order differences at an interior point
            P=np.array([.3,.25,.1,.2]); H=.05; st=[P]+[P+s*H*np.eye(4)[i] for i in range(4) for s in (1,-1,2,-2)]
            v,_=run(dl,n,k,kap,[tuple(p) for p in st],3.,1.5,2.); v=v.real
            lap=sum((16*(v[1+4*i]+v[2+4*i])-(v[3+4*i]+v[4+4*i])-30*v[0])/12 for i in range(4))/H**2
            print("    finite-difference Laplacian of G: %.1e"%lap,flush=True)
