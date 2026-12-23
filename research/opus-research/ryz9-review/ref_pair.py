#!/usr/bin/env python3
"""Referee's own construction and test (longdouble, NOT a certificate). t=1.
Everything is carried on the first block x in [x0,x1]: X_k(x)=S^k(x), U_k(x)=u(X_k(x)); one Chebyshev panel, one collocation
integral equation per block. Then the closed curve is rebuilt from POSITIONS only (Theta, r) and strip perimeters are measured
geometrically: root of <p,n>=1, arc length by Gauss quadrature of the spectral derivative of the positions, chords as distances.
usage: ref_pair.py  N j f eps eta [n]    (sigma=pi/N, Psi*=j pi/(2N), e0=eps sin(f Theta), f=4N or 2N)"""
import sys, numpy as np
LD=np.longdouble; pi=LD('3.14159265358979323846264338327950288')
N,j,f=map(int,sys.argv[1:4]); eps=LD(sys.argv[4]); eta=LD(sys.argv[5]); n=int(sys.argv[6]) if len(sys.argv)>6 else 48
Ps=j*pi/(2*N); sig=pi/N; a=pi/f; assert f in (2*N,4*N)
e0=lambda T:eps*np.sin(f*T); de0=lambda T:eps*f*np.cos(f*T)
def newt(x,s):                      # Theta + s e0(Theta) = x
    T=np.array(x,dtype=LD)
    for _ in range(80): T=T-(T+s*e0(T)-x)/(1+s*de0(T))
    return T
Phi=lambda l,m:np.sqrt(l*l+(1+m)**2)-(1+m)
def u0f(x): T=newt(x,-1); return np.tan(Ps+e0(T))
def G(x):
    T=newt(x,-1); e=e0(T); l=np.tan(Ps+e); A=Phi(l,(1+l*l)*de0(T)/(1-de0(T)))
    T=newt(x,1);  e=e0(T); l=np.tan(Ps+e); B=Phi(l,-(1+l*l)*de0(T)/(1+de0(T))); return A-B
# Chebyshev-Lobatto tools
k=np.arange(n+1); c=-np.cos(pi*k/n); c[0]=-1; c[-1]=1
V=np.cos(np.outer(np.arccos(np.clip(c,-1,1)),k)); w=np.ones(n+1,LD); w[0]=w[-1]=.5
def coef(F): return (2/LD(n))*w*(V.T@(w*F))          # DCT, exact in longdouble
def ev(C,s):                                           # Clenshaw
    s=np.asarray(s,LD); b1=0*s; b2=0*s
    for q in range(len(C)-1,0,-1): b1,b2=2*s*b1-b2+C[q],b1
    return s*b1-b2+C[0]
def dcoef(C):
    m=len(C)-1; D=np.zeros(m+2,LD)
    for q in range(m,0,-1): D[q-1]=(D[q+1] if q+1<m+2 else 0)+2*q*C[q]
    D[0]/=2; return D[:m] if m>0 else D[:1]
def icoef(C):                                          # antiderivative vanishing at -1
    m=len(C); E=np.zeros(m+1,LD); g=np.concatenate([C,np.zeros(2,LD)])
    E[1]=g[0]-g[2]/2
    for q in range(2,m+1): E[q]=(g[q-1]-g[q+1])/(2*q)
    E[0]=-(E[1:]*(-1.0)**np.arange(1,m+1)).sum(); return E
der=lambda F:ev(dcoef(coef(F)),c)
gx,gw=np.polynomial.legendre.leggauss(40); gx=gx.astype(LD); gw=gw.astype(LD)
for _ in range(3):                                     # polish the nodes in longdouble
    p0,p1=np.ones(40,LD),gx.copy()
    for q in range(2,41): p0,p1=p1,((2*q-1)*gx*p1-(q-1)*p0)/q
    dp=40*(gx*p1-p0)/(gx*gx-1); gx=gx-p1/dp
gw=2/((1-gx*gx)*dp*dp)
# fundamental arc symmetric about a/2
lo,hi=LD(0),a/2
F=lambda t:newt(t+e0(t),-1)-(a-t)
for _ in range(90):
    md=(lo+hi)/2
    if F(md)<0: lo=md
    else: hi=md
tl=(lo+hi)/2; tr=a-tl; mid=a/2; hw=(tr-tl)/2
T0=mid+hw*c
def arc(e):                                            # length of polar curve r=1/cos(Ps+e), e given at T0
    ce=coef(e); E=ev(ce,gx); d=ev(dcoef(ce),gx)/hw; P=Ps+E; return hw*(gw*np.sqrt(1+(np.tan(P)*d)**2)/np.cos(P)).sum()
b1=(c+LD('0.3'))*(1-c*c)**6; b2=(1-c*c)**6            # non symmetric bump, C^5 contact at the ends of D0
def data(mu): return eta*(b1+mu*b2)
m0,m1=LD(-1),LD(1); L0=arc(e0(T0)); f0,f1=arc(e0(T0)+data(m0))-L0,arc(e0(T0)+data(m1))-L0
for _ in range(60):
    if f1==f0 or f1==0: break
    m0,m1,f0=m1,m1-f1*(m1-m0)/(f1-f0),f1; f1=arc(e0(T0)+data(m1))-L0
mu=m1; print("block D0=[%.6f,%.6f] mu=%.5f length defect %.1e"%(tl,tr,mu,abs(f1)))
def forward(al,K,prop=True):
    """list of (X_k,e_k) on Chebyshev nodes; al = alpha at T0"""
    e=e0(T0)+al; X=T0-e; U=np.tan(Ps+e); out=[(X,e)]
    for it in range(K):
        dU=der(U); dX=der(X); X1=X+2*(np.arctan(U)-Ps); dX1=dX+2*dU/(1+U*U); g=G(X1)
        Q=g+Phi(U,-dU/dX1)
        assert Q.min()>0 and dX1.min()>0
        W=u0f(X1); 
        for q in range(200):                           # Picard + damping for U'=X1' R(U,Q)
            r=dX1*((W*W-Q*Q)/(2*Q)-1); Wn=U[-1]+ev(icoef(coef(r)),c); df=abs(Wn-W).max(); W=Wn
            if df<1e-18: break
        X,U=X1,W; out.append((X,np.arctan(U)-Ps))
        if a-X[0]<LD('1e-7'): break
    return out
K=int(sys.argv[7]) if len(sys.argv)>7 else 4000
def build(on):
    """panels over one period: list of functions s in[-1,1] -> (Theta,e) as coefficient pairs"""
    al=data(mu) if on else 0*c
    fw=forward(al,K); bw=forward(al[::-1],K)
    pan=[]; 
    for X,e in bw[1:][::-1]: pan.append((a-(X+e)[::-1],e[::-1]))
    for X,e in fw: pan.append((X+e,e))
    return pan
def close(pan):                                        # add unperturbed pieces up to a full period [0,sigma]
    A,B=pan[0][0][0],pan[-1][0][-1]; ext=[]
    geo=lambda p,q,m:[(p+(q-p)*(i+(c+1)/2)/m) for i in range(m)]
    left=[(T,e0(T)) for T in geo(LD(0),A,4)]; right=[(T,e0(T)) for T in geo(B,a,4)+geo(a,sig,24)]
    return left+pan+right
class Body:
    def __init__(s,pan):
        s.C=[(coef(T-T[0]),T[0],coef(1/np.cos(Ps+e))) for T,e in pan]
        s.st=np.array([T[0] for T,_ in pan]+[sig]); s.D=[(dcoef(A),dcoef(R)) for A,_,R in s.C]
        s.cum=np.concatenate([[LD(0)],np.cumsum([s.len(i,LD(1)) for i in range(len(pan))])]); s.per=s.cum[-1]
    def pt(s,i,t): A,o,R=s.C[i]; return o+ev(A,t),ev(R,t)
    def len(s,i,t):                                    # arc length of panel i from -1 to t
        x=-1+(t+1)*(gx+1)/2; r=ev(s.C[i][2],x); return (t+1)/2*(gw*np.hypot(ev(s.D[i][1],x),r*ev(s.D[i][0],x))).sum()
    def hit(s,phi,side):                               # end point of the line <p,n_phi>=1 : (arclength, tangent length)
        g=lambda T,r:r*np.cos(T-phi)-1                 # positive inside the cap
        q=np.floor((phi-pi/2)/sig); best=None
        lo,hi=(phi,phi+pi/2) if side>0 else (phi-pi/2,phi)
        for _ in range(70):                            # locate by bisection in the angle on panel starts
            md=(lo+hi)/2; m=np.floor(md/sig); i=min(np.searchsorted(s.st,md-m*sig,side='right')-1,len(s.C)-1)
            A,B=s.st[i]+m*sig,s.st[i+1]+m*sig
            r=lambda t:g(*(lambda z:(z[0]+m*sig,z[1]))(s.pt(i,t)))
            va,vb=r(LD(-1)),r(LD(1))
            if va*vb<=0: break
            if (va>0)==(side>0): lo=max(lo,B)
            else: hi=min(hi,A)
        ta,tb=LD(-1),LD(1)
        for _ in range(68):
            t=(ta+tb)/2
            if (r(t)>0)==(va>0): ta=t
            else: tb=t
        T,R=s.pt(i,(ta+tb)/2); T=T+m*sig
        return m*s.per+s.cum[i]+s.len(i,(ta+tb)/2), abs(R*np.sin(T-phi))
    def strip(s,phi):
        A,l=s.hit(phi,1); B,m=s.hit(phi,-1); return 2*N*s.per-2*(A-B)+2*(l+m)
P1=build(True); 
amp=lambda T,e:e-e0(T)
al0=max(abs(amp(T,e)).max() for T,e in P1)
rho=max(abs(1/np.cos(Ps+e)-1/np.cos(Ps+e0(T))).max() for T,e in P1)
print("blocks %d, uncovered ends %.1e %.1e, max|alpha|=%.3e, sup|rho_K-rho_M0|=%.3e"%(len(P1),P1[0][0][0],a-P1[-1][0][-1],al0,rho))
# decay and convexity
pr=[]; mnc=9; mnc0=9; dm=a/60     # double spectral differentiation is noise closer to the ends
for T,e in P1:
    dT=der(T); A=amp(T,e); A1=der(A)/dT; A2=der(A1)/dT; E1=A1+de0(T); E2=A2-f*f*e0(T); P=Ps+e
    pr.append((a-T[0],abs(A).max(),abs(A1).max(),abs(A2).max())); mnc=min(mnc,(np.cos(P)*(1-E1**2)-np.sin(P)*E2).min()) if min(T[0],a-T[-1])>dm else mnc
    P=Ps+e0(T); mnc0=min(mnc0,(np.cos(P)*(1-de0(T)**2)+np.sin(P)*f*f*e0(T)).min())
ep=-f*eps/(1+f*eps); lam=1+2*ep; l=np.tan(Ps); m=(1+l*l)*ep; PP=np.hypot(l,1+m); cp=(1+m)/PP; cm=(lam-m)/PP; ww=(1-cm)/(1-cp)/lam
kap=np.log(ww)/np.log(lam)
pr=np.array(pr[len(P1)//2:]); sel=(pr[:,0]<a/8)&(pr[:,0]>a/60)
if sel.sum()>3: q=pr[sel]; fit=[np.polyfit(np.log(q[:,0].astype(float)),np.log(q[:,i].astype(float)),1)[0] for i in (1,2,3)]
else: fit=[np.nan]*3
print("lambda=%.6f beta+=%.3f beta-=%.3f deg, w=%.6f lam^2=%.6f kappa=%.4f; fitted decay exponents of alpha,alpha',alpha'': %.3f %.3f %.3f"%(lam,np.degrees(np.arccos(cp)),np.degrees(np.arccos(cm)),ww,lam**2,kap,*fit))
print("convexity min(q+q'') over the modified arcs at distance > a/60 from the periodic orbits: K %.4f, M0 %.4f"%(mnc,mnc0))
K1=Body(close(P1)); M=Body(close(build(False)))
al=data(mu)
c0=close([(T0,e0(T0)+al)]); 
geo=lambda p,q,m_:[(p+(q-p)*(i+(c+1)/2)/m_) for i in range(m_)]
c0=[(T,e0(T)) for T in geo(LD(0),tl,16)]+[(T0,e0(T0)+al)]+[(T,e0(T)) for T in geo(tr,a,16)+geo(a,sig,24)]
Kc=Body(c0)
rng=np.random.default_rng(5); x0,x1=tl-e0(tl),tr-e0(tr); x2=tr+e0(tr)
phis=[Ps+LD(x)*sig for x in rng.random(30)]+[Ps+LD(x)*a for x in rng.random(50)]+[Ps+x0+LD(x)*(x2-x0) for x in rng.random(50)]
d=np.array([K1.strip(p)-M.strip(p) for p in phis]); dc=np.array([Kc.strip(p)-M.strip(p) for p in phis])
Lam=K1.per-M.per
print("per(K n S)-per(M0 n S): mean %.6e ; spread (max-min) over 130 random directions %.3e ; |mean-2 Lambda| %.1e"%(d.mean(),np.ptp(d),abs(d.mean()-2*Lam)))
print("control (bump on D0 only, not propagated): spread %.3e"%np.ptp(dc))
if f==4*N:
    r=max(abs(K1.strip(p)-K1.strip(p-sig/2)) for p in phis); print("L = K rotated by sigma/2: max |per(K n S)-per(L n S)| = %.3e ; sup|rho_K-rho_L| >= %.3e"%(r,rho))
    r0=max(abs(M.strip(p)-M.strip(p-sig/2)) for p in phis); print("   floor of the code: same number for the numerically built M0 (exactly 0 in theory) = %.3e"%r0)
print()
