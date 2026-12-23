"""Second referee, R^n (n>=4), V_1 of central hyperplane sections: FULL mode-m operator, no 2x2 reduction, kernel straight from the
principal curvatures of the section |y''|=R(zz), R^2=r^2-sigma^2 z^2 (own derivation).  Coordinates zt=z/a, sigmat=a*sigma."""
import numpy as np, sys
from scipy.special import eval_gegenbauer
from scipy.optimize import brentq
from lin3 import nodes,PI
from full3 import xmap,colloc
class Prof:   # r_theta(z)=sqrt(1-z^2/a^2)-theta a^-2 g, g''=W=(1-2z^2)e^{-z^2}/2 (|W|<=1/2, int_0^inf W=0), g=-e^{-z^2}/4
    def __init__(s,a,th): s.a,s.th=a,th
    def r(s,z):
        a,c=s.a,-s.th/s.a**2; v=np.sqrt(1-(z/a)**2); E=-np.exp(-z*z)/4
        return v+c*E,-z/a**2/v+c*E*(-2*z),-1/a**2/v**3+c*E*(4*z*z-2)
class Seg:    # gauge segment of the repair: gauge=(1-sig)*gauge(K_0)+sig*gauge(K_th); profile and derivatives found numerically
    def __init__(s,a,th,sig): s.a,s.sig=a,sig; s.A,s.B=Prof(a,0),Prof(a,th)
    def pol(s,P,eta):   # stretched polar: direction (cos w,sin w), tan w=z/(a r); gauge q and dq/dw, d2q/dw2
        z=np.zeros_like(eta)+np.minimum(eta/np.sqrt(1+(eta/s.a)**2),s.a*(1-1e-15))
        for _ in range(60):
            r,r1,_=P.r(z); z=z-(z-eta*r)/(1-eta*r1)
        r,r1,r2=P.r(z); zt=z/s.a; d1=r1*s.a; d2=r2*s.a**2     # curve (r(zt),zt) in the stretched half-plane
        rho=np.hypot(r,zt); w=np.arctan2(zt,r); D=r-zt*d1; q=1/rho; J=rho**2/D   # dzt/dw
        # q=<..>: in the polar plane 1/rho curve: q'(w)=-(r r'+zt)/rho^3*J ; q''+q=(-d2)*rho^3/D^3
        q1=-(r*d1+zt)/rho**3*J; q2=-d2*rho**3/D**3-q; return w,q,q1,q2
    def r(s,z):
        z=np.asarray(z,float); near=np.where(z<7,z,0.); u=s.r0(near); v=s.A.r(z); return tuple(np.where(z<7,p,q) for p,q in zip(u,v))   # g~e^{-49} beyond 7
    def zmax(s,sg):     # height where r=sg*z, read off in polar form
        e=np.array([1/sg]); w,q0,_,_=s.pol(s.A,e); _,q1,_,_=s.pol(s.B,e); return (s.a*np.sin(w)/((1-s.sig)*q0+s.sig*q1))[0]
    def r0(s,z):
        # find eta with profile height z
        z=np.asarray(z,float)
        lo=np.zeros_like(z); hi=np.full_like(z,1e14)
        def pt(eta):
            w,q0,p0,k0=s.pol(s.A,eta); _,q1,p1,k1=s.pol(s.B,eta); t=s.sig; q=(1-t)*q0+t*q1; return w,q,(1-t)*p0+t*p1,(1-t)*k0+t*k1
        f=lambda e:s.a*np.sin(pt(e)[0])/pt(e)[1]-z
        e=z/np.sqrt(np.maximum(1-(z/s.a)**2,1e-30))
        for _ in range(30):          # Newton in w
            w,q,p,k=pt(e); F=s.a*np.sin(w)/q-z; dF=s.a*(np.cos(w)*q-np.sin(w)*p)/q**2; w2=np.clip(w-F/dF,0,PI/2-1e-15); e=s.a*np.tan(w2)
        w,q,p,k=pt(e); c,sn=np.cos(w),np.sin(w); r=c/q; dr=(-sn*q-c*p)/q**2; dz=(c*q-sn*p)/q**2; d1=dr/dz
        d2=-(q+k)*q**0*1.0/(c*q-sn*p)**3*q**3     # r_zz (stretched) = -(q+q'') q^3/(q cos w - q' sin w)^3
        return r,d1/s.a,d2/s.a**2
def Pm(n,m,x): l=(n-3)/2; return eval_gegenbauer(m,l,x)/eval_gegenbauer(m,l,1.)
def full(n,P,m,N,b,q=16,nz=None):
    a=P.a; zz=colloc(nz or N,b); al,wt=nodes(max(a,8),0,q); M=[]
    for z0 in zz:
        st=np.sqrt((1-z0)/z0); sg=st/a                      # sigma~ and sigma
        f=lambda z:P.r(np.array([z]))[0][0]-sg*z; zm=P.zmax(sg) if hasattr(P,'zmax') else brentq(f,0,a*(1-1e-16),xtol=1e-14*a,rtol=1e-15)
        z=zm*np.sin(al); r,r1,r2=P.r(z); R2=np.maximum(r*r-sg*sg*z*z,1e-300); RRz=r*r1-sg*sg*z
        s2=1+sg*sg; Q=R2+RRz**2/s2; num=sg*sg*(r-z*r1)**2-r*r2*R2   # -R^3 R_zz
        ker=r*R2**((n-4)/2)*np.sqrt(s2)*num/(s2*Q**1.5)*Q**(-(n-3)/2)*Pm(n,m,sg*z/r)*(r-z*r1)
        zt=z/a; t2=zt*zt/(r*r+zt*zt); x=np.clip(xmap(t2,b),-1,1)
        M.append((ker*wt*zm*np.cos(al)*(1-t2)**(m/2))@np.cos(np.arccos(x)[:,None]*np.arange(N))*min(((z0+1/b**2)/z0)**(m/2),1e4))
    return np.array(M),zz
def sgn(n,P,m,N,b,ref=None):
    M=full(n,P,m,N,b)[0]; R=full(n,Prof(1.0000001,0),m,N,b)[0] if ref is None else ref; return int(np.linalg.slogdet(np.linalg.solve(R,M))[0])
if __name__=='__main__':
    for n in(4,5,6):
        for a in(8,16):
            ref=full(n,Prof(1.0000001,0),4,30,a)[0]
            print('n',n,'a',a,'mode 4 sign(det R^-1 T):',[(th,sgn(n,Prof(a,th),4,30,a,ref)) for th in(-1,-.5,-.25,0,.25,.5,1)],flush=True)
