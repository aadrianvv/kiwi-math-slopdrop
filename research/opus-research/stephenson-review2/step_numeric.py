"""Independent floating-point test of the Step Lemma (half-plane form).
Builds the actual zeros/poles tau^± from cells of sigma_R (sigma computed from closed-form
derivatives of the cut-off) and evaluates arg T(is), T = e^w Ehat B_+/B_-, DIRECTLY from the
products. sup|e^{-w}B_- - Ehat B_+| over H equals sup |T-1| on iR.
theta is larger than the 1/16 of the text (otherwise masses are ~64^k); usage: R theta k eta
Truncation: cells with |y-R|<d and y>Ymax are dropped."""
import sys, numpy as np
R,th,k,eta=float(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4])
Y=R**(2/3); d=R/10; Ymax=20*R
c0=.5*R*R*(1-4*Y*Y/R/R)**(-k)
t=lambda y: th*(y-R)**2/y**2
t1=lambda y: 2*th*R*(y-R)/y**3
t2=lambda y: 2*th*R*(3*R-2*y)/y**4
def K(w): return w**3/(w*w+R*R)*(w*w/(w*w+4*Y*Y))**k
def dK(w): return K(w)*(3/w-2*w/(w*w+R*R)+k*(2/w-2*w/(w*w+4*Y*Y)))
# smoothstep of degree 7 on [-1,1] (C^3)
def beta(v):
    q=np.clip((v+1)/2,0,1); return q**4*(35-84*q+70*q*q-20*q**3)
def bp(v):
    q=np.clip((v+1)/2,0,1); return 140*q**3*(1-q)**3/2
def bpp(v):
    q=np.clip((v+1)/2,0,1); return 420*q*q*(1-q)**2*(1-2*q)/4
gx,wx=np.polynomial.legendre.leggauss(16); gy,wy=np.polynomial.legendre.leggauss(4)
phi=lambda y: beta(20*(y/Y-1)-1)
def dens(x,y):              # density of sigma_R
    T,T1,T2=t(y),t1(y),t2(y); v=(x-T)/(eta*T)
    vx=1/(eta*T); vy=-x*T1/(eta*T*T); vyy=-x/eta*(T2/T**2-2*T1**2/T**3)
    kk=K(x+1j*y); dk=dK(x+1j*y)
    lap=bpp(v)*(vx**2+vy**2)+bp(v)*vyy
    # grad Re K = (Re K', -Im K')
    return phi(y)*(kk.real*lap+2*bp(v)*(vx*dk.real-vy*dk.imag))/(2*np.pi)
def levels(y0,sgn,stop):
    out=[y0]; y=y0
    while (y<stop if sgn>0 else y>stop):
        y+=sgn*eta*t(y); out.append(y)
    return np.array(out)
def cells(lo,hi,yc):        # masses and first moments about c = t(yc)+i yc
    m=np.empty(len(lo)); M=np.empty(len(lo),complex); A=np.empty(len(lo))
    for a in range(0,len(lo),20000):
        s=slice(a,a+20000); l,h=lo[s][:,None,None],hi[s][:,None,None]
        y=(l+h)/2+(h-l)/2*gy[None,:,None]; x=t(y)*(1+eta*gx[None,None,:])
        W=(h-l)/2*wy[None,:,None]*eta*t(y)*wx[None,None,:]*dens(x,y+0*x)
        c=(t(yc[s])+1j*yc[s])[:,None,None]
        m[s]=W.sum((1,2)); M[s]=(W*(x+1j*y-c)).sum((1,2)); A[s]=abs(W).sum((1,2))
    return m,M,A
frac=lambda u: u-np.floor(u+.5)
lm=levels(Y,1,R-d); up=levels(2*R,1,Ymax); dn=levels(2*R,-1,R+d)
ul=np.concatenate([dn[::-1],up[1:]]); i0=len(dn)-1
C1=cells(lm[:-1],lm[1:],lm[:-1]); 
ycu=np.where(np.arange(len(ul)-1)>=i0,ul[:-1],ul[1:]); C2=cells(ul[:-1],ul[1:],ycu)
B1=max(C1[2].max(),C2[2].max()); L=2*int(np.ceil(B1+1))
def tau(lev,yc,C,psi):      # psi given at every level
    c=t(yc)+1j*yc; p=t(lev)+1j*lev
    n=np.rint(C[0]+psi[:-1]-psi[1:]); assert abs(n-(C[0]+psi[:-1]-psi[1:])).max()<1e-6
    M=C[1]+psi[:-1]*(p[:-1]-c)-psi[1:]*(p[1:]-c)
    return c,n,M
def arg_tau(s,c,n,M):       # sum over tau of 2arg(z-is)+2arg(zbar-is), i.e. arg of prod b_z b_zbar
    z=c+M/L; tot=0
    for sg in (1,-1):       # mirror zeros: value at s = -(value at -s)
        # L*(arg(z')-arg(c)) + n*arg(c), computed stably
        tot+= sg*np.sum(2*L*np.angle((z-1j*sg*s)/(c-1j*sg*s))+2*n*np.angle(c-1j*sg*s))
    return tot
Eph=lambda s: s+c0/(s-R)+c0/(s+R)
psi1=frac(np.concatenate([[0],np.cumsum(C1[0])])); T1_=tau(lm,lm[:-1],C1,psi1)
Q=np.concatenate([[0],np.cumsum(C2[0])]); Q-=Q[i0]
def upper(psi): return tau(ul,ycu,C2,frac(psi+Q))
tot=lambda s,U: frac((Eph(s)+arg_tau(s,*T1_)+arg_tau(s,*U))/(2*np.pi))*2*np.pi
psi=0.
for _ in range(4): psi=frac(psi+tot(3*R,upper(psi))/(2*np.pi))
U=upper(psi)
print(f"R={R} Y={Y:.1f} theta={th} k={k} eta={eta} cells={len(lm)+len(ul)} B1={B1:.3g} L={L} c0/R^2={c0/R/R:.3f}")
print(f" 2*max|kappa| on gate edge (size of the k-part): {2*abs(K(1.1j*Y)):.3f}")
S1=np.concatenate([np.linspace(0,1.1*Y,6),np.linspace(1.15*Y,.75*R,14)]); S2=np.linspace(1.3*R,5*R,8)
a=np.array([tot(s,U) for s in S1]); b=np.array([tot(s,U) for s in S2])
print(f" sup|arg T| gate+middle arm {abs(a).max():.4f} (at s/Y={S1[abs(a).argmax()]/Y:.2f}); upper arm {abs(b).max():.4f}; psi={psi:.3f}")
X=1.; 
def neglog(Z,mult): return sum(np.sum(mult*.5*np.log1p(4*X*z.real/abs(X-z)**2)) for z in (Z,Z.conj()))
print(f" -log B_-(1) <= {sum(neglog(q[0],L-q[1]) for q in (T1_,U)):.4g}  (before cancellation); 2c0/(1+R^2)={2*c0/(1+R*R):.4f}")
# --- predicted eta->0 phase: int_0^s d_x u(is') ds' + contribution of sigma_J (both O(eps_1)) ---
q,wq=np.polynomial.legendre.leggauss(60)
yy=Y*(1.05+.05*q); wyy=.05*Y*wq; P=[];Wt=[]
for a_,b_ in ((0,1-eta),(1-eta,1+eta)):
    x=t(yy)[:,None]*((a_+b_)/2+(b_-a_)/2*q[None,:]); y=yy[:,None]+0*x
    T,T1=t(y),t1(y); v=(x-T)/(eta*T); by=bp(v)*(-x*T1/(eta*T*T)); bb=beta(v)
    p=20*(y/Y-1)-1; f1=bp(p)*20/Y; f2=bpp(p)*400/Y/Y; kk=K(x+1j*y).real; ky=-dK(x+1j*y).imag
    de=(2*kk*f1*by-kk*f2*(1-bb)-2*(1-bb)*f1*ky)/(2*np.pi)
    P.append((x+1j*y).ravel()); Wt.append((de*wyy[:,None]*t(yy)[:,None]*(b_-a_)/2*wq[None,:]).ravel())
P=np.concatenate(P); Wt=np.concatenate(Wt)
print(f" |sigma_J| (both halves) = {2*abs(Wt).sum():.4f}")
La=lambda s: np.sum(Wt*(2*np.angle(P-1j*s)+2*np.angle(P.conj()-1j*s)))
def pred(s):
    s=max(s,1e-6)
    g=np.linspace(0,min(abs(s),1.1*Y),4001)[1:]; kp=dK(1j*g+0).real*(1-phi(g))
    return np.trapezoid(np.r_[0,kp],np.r_[0,g])-La(s)   # int_0^s P_z = -(Lambda_s-Lambda_0)
pr=np.array([pred(s) for s in S1]); re=(a-pr+np.pi)%(2*np.pi)-np.pi
print(f" predicted eps_1-part sup {abs(pr).max():.4f};  residual after subtracting it: {abs(re).max():.4f} at s/Y={S1[abs(re).argmax()]/Y:.2f}")
