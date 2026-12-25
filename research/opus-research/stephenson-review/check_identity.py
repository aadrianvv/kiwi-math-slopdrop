"""Independent end-to-end test of the Step Lemma (floating point).
A. (3.2) at points near +-iR and near the gate edge.
B. Build the integer point masses tau_i (cells, psi_i, moments) and measure the phase of
   T(is)=e^w Ehat B_+/B_- on iR, truncated near R: truncated part replaced by sigma itself.
Derivatives of the cut-off are closed forms written by hand (no finite differences).
"""
import numpy as np, sys
R=float(sys.argv[1]); k=int(sys.argv[2]); th=float(sys.argv[3]); eta=float(sys.argv[4]); cut=float(sys.argv[5])
Y=R**(2/3); c0=R**2/2*(1-4*Y**2/R**2)**(-k)
t=lambda y: th*(y-R)**2/y**2
t1=lambda y: 2*th*R*(y-R)/y**3
t2=lambda y: 2*th*R*(3*R-2*y)/y**4
# smoothstep of degree 7 (C^3) instead of C-infinity: enough for the test
def S(v):
    v=np.clip(v,0,1); return v**4*(35-84*v+70*v**2-20*v**3)
def S1(v):
    v=np.clip(v,0,1); return 140*v**3*(1-v)**3
def S2(v):
    v=np.clip(v,0,1); return 420*v**2*(1-v)**2*(1-2*v)
def Kd(w):
    a=w**3/(w**2+R**2)*(w**2/(w**2+4*Y**2))**k
    l=3/w-2*w/(w**2+R**2)+k*(2/w-2*w/(w**2+4*Y**2))
    return a,a*l
def sig(x,y):
    """density of sigma=(1/2pi) Lap(chi Re K), y>0"""
    a,d=Kd(x+1j*y); U=a.real; Ux=d.real; Uy=-d.imag
    T=t(y);T1=t1(y);T2=t2(y)
    q=(x-T)/(eta*T); qx=1/(eta*T); qy=-x*T1/(eta*T*T)
    qyy=-x*T2/(eta*T*T)+2*x*T1**2/(eta*T**3)
    v=(q+1)/2; B=S(v);B1=S1(v)/2;B2=S2(v)/4
    f=(y/Y-1)/.1; F=S(f);F1=S1(f)/(.1*Y);F2=S2(f)/(.1*Y)**2
    Bx=B1*qx;By=B1*qy;LB=B2*(qx**2+qy**2)+B1*qyy
    # chi=1-F(1-B)
    cx=F*Bx; cy=-F1*(1-B)+F*By; Lc=F*LB+2*F1*By-F2*(1-B)
    return (U*Lc+2*(cx*Ux+cy*Uy))/(2*np.pi)
gx,gw=np.polynomial.legendre.leggauss(24); hx,hw=np.polynomial.legendre.leggauss(8)
L_=lambda z,s: 2*np.arctan2(z.imag-s,z.real)
def levels(a,b,up):
    out=[a]
    while (out[-1]<b if up else out[-1]>b): out.append(out[-1]+(1 if up else -1)*eta*t(out[-1]))
    return np.array(out)
def cells(lo,hi):
    yy=(lo+hi)[:,None]/2+(hi-lo)[:,None]/2*hx; T=t(yy)[:,:,None]
    X=T*(1+eta*gx); Yg=np.broadcast_to(yy[:,:,None],X.shape)
    W=T*eta*gw*((hi-lo)[:,None,None]/2)*hw[None,:,None]
    # sigma_J has a part with x<(1-eta)t: treated separately (inner)
    return (X+1j*Yg).reshape(len(lo),-1),(sig(X,Yg)*W).reshape(len(lo),-1)
mid=levels(Y,R-cut,True); upl=levels(2*R,R+cut,False)[::-1]; upr=levels(2*R,60*R,True)
up=np.concatenate([upl,upr[1:]])
# inner part of sigma_J: Y<y<1.1Y, x<(1-eta)t
yy=Y+.05*Y*(1+gx); T=t(yy)[:,None]; X=T*(1-eta)/2*(1+gx); Yg=np.broadcast_to(yy[:,None],X.shape)
zJ=(X+1j*Yg).ravel(); wJ=(sig(X,Yg)*(T*(1-eta)/2*gw)*(.05*Y*gw)[:,None]).ravel()
res=[]
BS=400
svals={'gate':np.linspace(-.99*Y,.99*Y,9),'edge':np.linspace(1.0*Y,1.3*Y,7),'middle':np.linspace(1.4*Y,R-4*cut,9),'upper':np.concatenate([np.linspace(R+4*cut,2*R,6),[3*R,5*R,10*R]])}
sall=np.concatenate(list(svals.values()))
errph=np.zeros(len(sall)); fieldR=np.zeros(len(sall)); sph=np.zeros(len(sall)); n_tot=0; mx=0;
P=lambda z,s: 2*z.real/(z.real**2+(s-z.imag)**2)
mmax=0; allints=[]
psi0=.37
for arm,lev,i0 in (('m',mid,0),('u',up,len(upl)-1)):
    lo,hi=lev[:-1],lev[1:]; m=np.zeros(len(lo)); Z=[];
    data=[]
    for a in range(0,len(lo),BS):
        z,d=cells(lo[a:a+BS],hi[a:a+BS]); m[a:a+BS]=d.sum(1); mmax=max(mmax,abs(d).sum(1).max())
        for j,s in enumerate(sall): fieldR[j]+=(d*(P(z,s)+P(z,-s))).sum()
        data.append(a)
    cum=np.concatenate([[0],np.cumsum(m)]); cum=cum-cum[i0]
    ps=cum+(0 if arm=='m' else psi0); ps=(ps+.5)%1-.5
    p=t(lev)+1j*lev
    L=2*int(np.ceil(mmax+1))
    for a in data:
        z,d=cells(lo[a:a+BS],hi[a:a+BS]); e=a+len(z); c=p[a:e]; pa=ps[a:e]; pb=ps[a+1:e+1]; qb=p[a+1:e+1]
        n=d.sum(1)+pa-pb; allints.append(abs(n-np.round(n)).max())
        M=(d*(z-c[:,None])).sum(1)+pa*(p[a:e]-c)-pb*(qb-c)
        zp=c+M/L; n=np.round(n); n_tot+=len(z); mx=max(mx,(abs(M/L)/(4*eta*c.real)).max())
        for j,s in enumerate(sall):
            for ss,sg in ((s,1),(-s,-1)):
                E=(d*L_(z,ss)).sum()+(pa*L_(p[a:e],ss)-pb*L_(qb,ss)-L*L_(zp,ss)+(L-n)*L_(c,ss)).sum()
                errph[j]+=sg*E
def dux(s):
    s=abs(s); 
    if s>=1.1*Y: return 0.
    f=(s/Y-1)/.1; return (1-S(f))*Kd(1j*s+0j)[1].real if s>0 else 0.
print("cells",n_tot,"max |sigma_R|(P_i)",round(mmax,3),"L",L,"noninteger",max(allints),"max|M/L|/rho",round(mx,3))
print("|sigma_J inner|",2*abs(wJ).sum(),"eps1",2*.5625**k)
off=0
for nm,sv in svals.items():
    print(nm)
    for s in sv:
        j=off; off+=1
        lhs=1-c0/(s-R)**2-c0/(s+R)**2; rhs=dux(s)+fieldR[j]+(wJ*(P(zJ,s)+P(zJ,-s))).sum()
        print("  s/R=%8.4f lhs %12.5f rhs %12.5f   phase err of integer replacement %9.5f"%(s/R,lhs,rhs,errph[j]))
