"""Floating-point checks (not used in the proof) for a non-symmetric body with a generic meridian:
(A) fixed-plane derivative of the section volume = m0 * T psi with kernel b(x,u)
"""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import eval_gegenbauer,gamma
from check_operator import Z
from scipy.optimize import brentq
TX,TW=leggauss(300)
class Body:
    """meridian gamma(u)=rho(u)(cos u,sin u)+w(u)(-sin u,cos u), rho even cosine series, w odd sine series"""
    def __init__(s,rho,w): s.rho=np.array(rho,float);s.w=np.array(w,float)
    def g(s,u,d=0):
        u=np.asarray(u,dtype=float)
        m=np.arange(len(s.rho));r=sum(c*np.cos(k*u) for k,c in enumerate(s.rho));rp=sum(-k*c*np.sin(k*u) for k,c in enumerate(s.rho))
        w=sum(c*np.sin(k*u) for k,c in enumerate(s.w));wp=sum(k*c*np.cos(k*u) for k,c in enumerate(s.w))
        r=r+0*u;rp=rp+0*u;w=w+0*u;wp=wp+0*u
        if d==0: return np.array([r*np.cos(u)-w*np.sin(u), r*np.sin(u)+w*np.cos(u)])
        return np.array([rp*np.cos(u)-r*np.sin(u)-wp*np.sin(u)-w*np.cos(u), rp*np.sin(u)+r*np.cos(u)+wp*np.cos(u)-w*np.sin(u)])
    def chord(s,x,a):
        p=s.g(x+a);m=s.g(x-a);D=p-m;l=np.sqrt((D**2).sum(0));e=D/l;n=np.array([e[1],-e[0]]);q=(n*p).sum(0)
        return n,q,e,l,(e*p).sum(0),(e*m).sum(0)
def bker(B,x,u,a,n):
    nn,q,*_=B.chord(x,a)
    def ee(x,u):
        P=nn[0]*B.g(u)[0]+nn[1]*B.g(u)[1]-q
        return P/(np.cos(u-x)-np.cos(a))
    gu=B.g(u);gp=B.g(u,1);S=np.sqrt((gp**2).sum(0))
    return (np.sin(x)/nn[1])**(n-3)*S*gu[1]/np.sin(u)*(ee(x,u)*ee(x,-u))**((n-4)/2)
def Tpsi(B,psi,x,a,n):
    # average over round section {omega.nu_x=cos a}: cos u=cos a cos x + sin a sin x cos t, weight sin^{n-3} t
    t=(TX+1)/2*np.pi;w=TW*np.sin(t)**(n-3);w=w/w.sum()
    u=np.arccos(np.cos(a)*np.cos(x)-np.sin(a)*np.sin(x)*np.cos(t))
    return np.sum(w*psi(u)*bker(B,x,u,a,n))
def section(B,n,th,q):
    # plane at angle th height q; vol=|S^{n-3}|/(n-2) ... = omega_{n-2} int (Y^2-y^2)^{(n-2)/2} ds along the chord, s with Gauss
    nu=np.array([np.cos(th),np.sin(th)]);e=np.array([-np.sin(th),np.cos(th)])
    F=lambda u:nu@B.g(u)-q
    us=np.linspace(th-np.pi/2,th+np.pi/2,41);v=[F(u) for u in us];roots=[brentq(F,us[i],us[i+1],xtol=1e-15) for i in range(40) if v[i]*v[i+1]<0]
    s0,s1=sorted(float(e@B.g(u)) for u in roots)
    t=(TX+1)/2*np.pi;s=(s0+s1)/2-(s1-s0)/2*np.cos(t);ws=TW*np.pi/2*(s1-s0)/2*np.sin(t)
    z=q*nu[0]+s*e[0];y=q*nu[1]+s*e[1]
    # invert X(u)=z on [0,pi]
    lo=np.zeros_like(z);hi=np.full_like(z,np.pi)
    for _ in range(60):
        mid=(lo+hi)/2;b=B.g(mid)[0]>z;lo=np.where(b,mid,lo);hi=np.where(b,hi,mid)
    Y=B.g((lo+hi)/2)[1]
    vb=np.pi**((n-2)/2)/gamma(n/2)
    return vb*np.sum(ws*np.maximum(Y**2-y**2,0)**((n-2)/2))
if __name__=="__main__":
    B=Body([1,.01,.02,.03,-.01],[0,.02,.01,-.01])
    psi=lambda u:np.cos(3*u)+.5*np.cos(2*u)+.2
    for n in (3,5,6,7):
        a=np.arccos(np.sqrt(3/(n+2)));m0=2*np.pi**((n-1)/2)/gamma((n-1)/2)*np.sin(a)**(n-3)
        r=[]
        for x in (.4,1.2,2.2,-0.9):
            nn,q,*_=B.chord(x,a);th=np.arctan2(nn[1],nn[0])
            # normal displacement psi N at first order: use new meridian sampled -> cosine/sine fit
            def pert(eps):
                N=256;u=2*np.pi*np.arange(N)/N;g=B.g(u);gp=B.g(u,1);S=np.sqrt((gp**2).sum(0));Nn=np.array([gp[1],-gp[0]])/S
                g=g+eps*psi(u)*Nn;rad=g[0]*np.cos(u)+g[1]*np.sin(u);tan=-g[0]*np.sin(u)+g[1]*np.cos(u)
                K=60;return Body([rad.mean()]+[2*np.mean(rad*np.cos(k*u)) for k in range(1,K)],[0]+[2*np.mean(tan*np.sin(k*u)) for k in range(1,K)])
            e=1e-4;d=(section(pert(e),n,th,q)-section(pert(-e),n,th,q))/(2*e)
            r.append(abs(d-m0*Tpsi(B,psi,x,a,n)))
        print("(A) n",n,"max defect %.1e"%max(r))
