"""Numerical sanity checks (floating point; not part of the proof) for the Step Lemma of PROOF.md.
(1) identity (3.2):  1 - c0/(s-R)^2 - c0/(s+R)^2 = d_x u(is) + int P_z(s) dsigma(z)
(2) the matched integer point masses tau_i: error of one cell against the bound (3.5)
Run: python check_step.py        (a few seconds)
"""
import numpy as np
R=300.; Y=R**(2/3); k=2; th=0.15; eta=0.1
f=lambda u: np.where(u>1e-9,np.exp(-1/np.maximum(u,1e-9)),0.)
def beta(q):
    a=(q+1)/2; return np.where(q<=-1,0,np.where(q>=1,1,f(a)/(f(a)+f(1-a)+1e-300)))
phi=lambda v: beta(2*(v-1)/0.1-1)
K=lambda w: w**3/(w**2+R**2)*(w**2/(w**2+4*Y**2))**k
t=lambda y: th*(y-R)**2/y**2
c0=R**2/2*(1-4*Y**2/R**2)**(-k)
def u(x,y): return (1-phi(y/Y)*(1-beta((x-t(y))/(eta*t(y)))))*K(x+1j*y).real
def dens(x,y,h):
    s=-60*u(x,y)
    for dx,dy in((h,0),(-h,0),(0,h),(0,-h)): s=s+16*u(x+dx,y+dy)-u(x+2*dx,y+2*dy)
    return s/(12*h*h)/(2*np.pi)
gx,gw=np.polynomial.legendre.leggauss(120)
g8x,g8w=np.polynomial.legendre.leggauss(10)
P=lambda x,y,s: 2*x/(x*x+(s-y)**2)
def breaks(a,b,cen,smax,smin):
    """panels on [a,b], size ~ 0.1*(distance to R), 0.2*(distance to s and to 2Y), floor 0.2 t"""
    out=[a]
    while out[-1]<b:
        y=out[-1]; step=0.1*min(y,abs(y-R))
        for c in cen: step=min(step,max(0.2*abs(y-c),0.2*t(y)))
        if y<1.12*Y: step=min(step,0.01*Y)
        out.append(min(y+step,b))
    return out
def field(s):
    tot=0.
    d0=0.05
    lev1=breaks(Y,R-d0,[abs(s),2*Y],0,0)
    # upper arm, from R+d0
    lev2=breaks(R+d0,3e5,[abs(s),2*Y],0,0)
    for lev in (lev1,lev2):
        for a,b in zip(lev[:-1],lev[1:]):
            yy=((a+b)/2+(b-a)/2*g8x)[:,None]; wy=((b-a)/2*g8w)[:,None]
            T=t(yy); h=eta*T*1e-2
            segs=[(T*(1-eta),T*(1+eta))]
            if a<1.1*Y: segs.append((2.1*h,T*(1-eta)))
            for p,q in segs:
                X=(p+q)/2+(q-p)/2*gx[None,:]; W=(q-p)/2*gw[None,:]
                tot+=np.sum(dens(X,yy+0*X,h)*W*wy*(P(X,yy,s)+P(X,-yy,s)))
    return tot
print("(1)  s/R      left side   right side")
for s in [0.,.5*Y,.9*Y,1.3*Y,2*Y,3*Y,.5*R,1.5*R,2*R,4*R]:
    e=1e-4; dk=(K(1j*(s+e)).imag-K(1j*(s-e)).imag)/(2*e); du=(1-phi(s/Y))*dk if s<1.1*Y else 0
    print("   %6.3f %12.5f %12.5f"%(s/R,1-c0/(s-R)**2-c0/(s+R)**2,du+field(s)))
print("(2)  eta      cell mass   error/( rho^2/|c-is|^2 )   at s = Im c, Im c + t, Im c + 5t")
for eta in (0.1,0.05,0.025):
    y0=2*R; T=t(y0); ci=T+1j*y0
    yy=(y0+eta*T/2+eta*T/2*gx)[:,None]; TT=t(yy)
    X=TT*(1+eta*gx[None,:]); W=TT*eta*gw[None,:]*(eta*T/2*gw)[:,None]
    d=dens(X,yy+0*X,eta*T*1e-2)*W; Z=X+1j*yy
    m=d.sum(); psi=.37; m2=(psi+m+.5)%1-.5; p0=t(y0)+1j*y0; y1=y0+eta*T; p1=t(y1)+1j*y1
    n=m+psi-m2; M=(d*(Z-ci)).sum()+psi*(p0-ci)-m2*(p1-ci); L=2*int(np.ceil(abs(d).sum()+1))
    r=[]
    for s in (y0,y0+T,y0+5*T):
        L_=lambda z: 2*np.angle(z-1j*s)
        E=(d*L_(Z)).sum()+psi*L_(p0)-m2*L_(p1)-L*L_(ci+M/L)+(L-round(n))*L_(ci)
        r.append(E/((4*eta*T)**2/abs(ci-1j*s)**2))
    print("   %5.3f %10.5f (n=%.8f) "%(eta,m,n)+"  ".join("%9.4f"%v for v in r))
