"""Floating-point illustration (not part of the proof).  p=2, axes a=(1,1.7): build H^{lambda,zeta} of PROOF.md section 5
from the coupled radial system, and test in physical coordinates (x1,x2,z), by finite differences:
  (Delta+zeta^2)H = 0 inside, across the focal set x1=0, across the wall, and outside; and the wall trace c_n phi_n Y_n.
Also test the contour functional L_j, and the full double-contour lifting for the parabola x line (p=1), data xi^a tau^kap.
"""
import numpy as np, mpmath as mp
from scipy.integrate import solve_ivp
from math import factorial
r0=1.0; dl=np.array([0.,.7]); p=2
J=24; M=2*J+1; nth=256; th=2*np.pi*np.arange(nth)/nth
modes=[(0,'c')]+[(n,s) for n in range(1,J+1) for s in 'cs']
B=np.array([np.cos(n*th) if s=='c' else np.sin(n*th) for n,s in modes])
nrm=(B*B).mean(1); w1,w2=np.cos(th),np.sin(th)
dB=np.array([-n*np.sin(n*th) if s=='c' else n*np.cos(n*th) for n,s in modes]); deg=np.array([n for n,_ in modes])
G=lambda f:(B@f.T/nth/nrm[:,None])               # columns: projection of f_k on modes
C1,C2=G(B*w1**2),G(B*w2**2)
# X_B = -(b1-b2) w1 w2 L12, L12=d/dtheta ; div X_B = b1(1-2w1^2)+b2(1-2w2^2)
XX=G(-w1*w2*dB+.5*(1-2*w1**2)*B); 
def rhs(r,v,lam,ze):
    v=v.reshape(2*M,-1); u,du=v[:M],v[M:]
    d1,d2=r*r+dl[0],r*r+dl[1]; b1=1.0; b2=r*r/d2
    WpW=r/d2                                      # W=sqrt(r^2+.7)
    Bu=(deg**2)[:,None]*u/d2                      # -(r^2/(d1 d2)) L^2
    # calX = b1*X_1+b2*X_2, X_2=-X_1 for p=2
    f=Bu+lam*(b1*(C1@u)+b2*(C2@u))-2j*ze*(b1-b2)*(XX@u)-ze**2*r*r*u
    return np.concatenate([du,-WpW*du+f]).ravel()
def solve(lam,ze,n,T):
    # regular at r=0: even under w1->-w1 : u'(0)=0 ; odd: u(0)=0.  reflection theta->pi-theta
    par=np.array([(1 if n_%2==0 else -1)*(1 if s=='c' else -1) for n_,s in modes])
    V0=np.zeros((2*M,M),complex)
    for m in range(M): V0[m if par[m]==1 else M+m,m]=1
    s=solve_ivp(rhs,(0,r0),V0.ravel(),args=(lam,ze),rtol=1e-11,atol=1e-13,method='DOP853')
    Vr=s.y[:,-1].reshape(2*M,M); g=np.zeros(M); g[modes.index(n)]=1
    co=np.linalg.solve(Vr[:M],g); 
    return solve_ivp(rhs,(0,T),(V0@co),args=(lam,ze),rtol=1e-11,atol=1e-13,method='DOP853',dense_output=True)
def phi(n,q,lam,ze,pp=2):
    c0,c1,s,k=0,1+0j,1+0j,0
    while k<200:
        k+=1; c0,c1=c1,-(lam*c1+ze**2*c0)/(4*k*(k+n+pp/2-1)); s+=c1*q**k
        if k>10 and abs(c1*q**k)+abs(c0*q**k)<1e-17*abs(s): break
    return s
def cn(n,lam,ze,pp=2):
    c=1+0j
    for l in range(n-2,-1,-2): c*=-(lam-1j*ze*(2*l+pp))/((2*l+pp)*(2*l+pp+2))
    return c
def H(x1,x2,z,sol,lam,ze):
    f=lambda s:x1*x1/s+x2*x2/(s+dl[1])-s-2*z
    lo,hi=1e-18,50.
    for _ in range(200):
        mid=.5*(lo+hi)
        if f(mid)>0: lo=mid
        else: hi=mid
    r=np.sqrt(lo); y=np.array([x1/r,x2/np.sqrt(r*r+dl[1])]); q=y@y; t=np.arctan2(y[1],y[0]); R=np.sqrt(q)
    u=sol.sol(r)[:M]; tot=0
    for m,(n,s) in enumerate(modes):
        if n>18: break
        tot+=u[m]*cn(n,lam,ze)*phi(n,q,lam,ze)*R**n*(np.cos(n*t) if s=='c' else np.sin(n*t))
    return tot
lam=9*np.exp(1.9j); ze=0.55*np.exp(0.7j)
for n in ((2,'c'),(3,'s'),(1,'c')):
    sol=solve(lam,ze,n,1.7); h=0.02
    F=lambda a:H(*a,sol,lam,ze)
    for name,P in (("inside",(.3,.25,.1)),("focal",(1e-9,.2,.6)),("focal2",(.004,.1,.5)),("wall",(.5,.4,(.25+.16/1.7-1)/2)),("outside",(.7,.8,-.6))):
        P=np.array(P); s=ze**2*F(P)
        c=[(1,8/5),(2,-1/5),(3,8/315),(4,-1/560)]
        for i in range(3):
            e=np.eye(3)[i]*h
            s+=(-205/72*F(P)+sum(w*(F(P+k*e)+F(P-k*e)) for k,w in c))/h**2
        print(n,name,"H=%.6f%+.6fi"%(F(P).real,F(P).imag)," residual %.1e"%abs(s))
    y=np.array([.6,-.35]); q=y@y; t=np.arctan2(y[1],y[0])
    ex=cn(n[0],lam,ze)*phi(n[0],q,lam,ze)*q**(n[0]/2)*(np.cos(n[0]*t) if n[1]=='c' else np.sin(n[0]*t))
    print(n,"wall trace error %.1e"%abs(F((y[0],np.sqrt(1.7)*y[1],(q-1)/2))-ex))
# --- parabola x line, exact double contour (p=1): wall r=1, x=r*xi, z=(xi^2-r^2)/2
mp.mp.dps=30
def ser(lam,ze,sg,n,w):   # solves f''=(sg*lam - ze^2 w^2) f ; n=0 even, 1 odd, normalized f~w^n
    a0,a1=mp.mpc(0),mp.mpc(1); s=mp.mpc(1); q=w*w; k=0
    while True:
        k+=1; a0,a1=a1,(sg*lam*a1-ze**2*a0)/(2*k*(2*k+2*n-1)); t=a1*q**k; s+=t
        if k>8 and abs(t)<mp.mpf(10)**-28*(1+abs(s)): break
    return s*w**n
def lift(n,k,ka,xi,r,t,C1=3):
    K=mp.mpf(max(1,n+2*k+ka)); La=C1*K*K; th0=2*mp.pi/3; tot=mp.mpc(0); q,ta=None,None
    nz=16
    import sympy as sy
    qq,tt=sy.symbols('q t'); Pp=lambda f:4*qq*sy.diff(f,qq,2)+2*(2*n+1)*sy.diff(f,qq)+qq*sy.diff(f,tt,2)
    ms=[]
    for e in range(ka//2+1):
        f=qq**k*tt**ka
        for _ in range(k+2*e): f=sy.expand(-Pp(f))
        ms.append((k+2*e,ka-2*e,int((sy.diff(f,tt,ka-2*e) if ka-2*e else f).subs({qq:0,tt:0}))))
    gx,gw=np.polynomial.legendre.leggauss(40)
    pts=[]
    for a in range(6):                                        # arc
        lo=-th0+a*th0/3; 
        for x,wt in zip(gx[:],gw): 
            ang=lo+(x+1)/2*th0/3; l=La*mp.expj(ang); pts.append((l,l*1j*mp.mpf(wt)/2*th0/3))
    for a in range(12):                                       # rays
        lo,L=La+a*12*K,12*K
        for x,wt in zip(gx,gw):
            s=lo+(x+1)/2*L
            for sg in (1,-1): pts.append((s*mp.expj(sg*th0),sg*mp.expj(sg*th0)*mp.mpf(wt)/2*L))
    for a in range(nz):
        z=K*mp.expjpi(mp.mpf(2*a+1)/nz)
        for l,dl_ in pts:
            Hv=ser(l,z,1,n,r)/ser(l,z,1,n,mp.mpf(1))*ser(l,z,-1,n,xi)*mp.exp(z*t)
            for j,i,m in ms:
                Tj=sum((-l/K)**ii/mp.factorial(ii) for ii in range(j+1))
                tot+=m*z**(-i)/nz*Hv*mp.exp(l/K)*Tj*l**(-j-1)*dl_/(2j*mp.pi)
    return tot
for (n,k,ka) in ((0,1,0),(1,0,2),(0,1,2)):
    v=lift(n,k,ka,mp.mpf('0.7'),mp.mpf(1),mp.mpf('0.4')); ex=mp.mpf('0.7')**(n+2*k)*mp.mpf('0.4')**ka
    print("double contour, data xi^%d t^%d:"%(n+2*k,ka),mp.nstr(v,12),"expected",mp.nstr(ex,12))
