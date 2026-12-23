# independent test of Prop.1 / Lemma 8 / Lemma 7:  own implementation (Fourier grids + Gegenbauer recurrence matrices)
import numpy as np, sys
from scipy.special import gammaln
from math import gamma
def setup(n,h,K):
    lam=(n-2)/2; a=np.arccos(h); k=lam+np.arange(K)
    Z=np.zeros(K); Z[0]=1; Z[1]=h
    for l in range(1,K-1): Z[l+1]=(2*(l+lam)*h*Z[l]-l*Z[l-1])/(l+2*lam)
    c=gamma(2*lam)/gamma(lam)*(2*np.sin(a))**(-lam)
    ds=Z*k**lam/c
    r=-lam*(1-lam)/np.tan(a)/2
    G=np.zeros((K,K))
    for l in range(K):
        if l+1<K: G[l+1,l]=(k[l]+lam)/(2*k[l])
        if l>0: G[l-1,l]=(k[l]-lam)/(2*k[l])
    return dict(n=n,lam=lam,a=a,h=h,k=k,Z=Z,c=c,ds=ds,r=r,G=G,K=K,phi=k*a-np.pi*lam/2)
N=96
x=2*np.pi*np.arange(N)/N+0.0131   # shifted grid: avoids sin=0 and u=x+-a
m=np.fft.fftfreq(N,1/N)
def F(u): return np.fft.fft(u)/N*np.exp(-1j*m*x[0])
def ev(c,y): return np.exp(1j*np.multiply.outer(y,m))@c
def shift(u,s): return ev(F(u),x+s)
def der(u): return ev(1j*m*F(u),x)
def tsolve(rhs,a):   # (T_a - T_-a)^-1, mean zero
    c=F(rhs); d=2j*np.sin(m*a); d[0]=1; c=c/d; c[0]=0; return ev(c,x)
def objects(gx,gy,P):   # gx: cos coeffs, gy: sin coeffs of the meridian
    a,n,lam,h=P['a'],P['n'],P['lam'],P['h']
    mx=np.arange(len(gx)); my=np.arange(len(gy))
    X=lambda t: np.cos(np.multiply.outer(t,mx))@gx; Y=lambda t: np.sin(np.multiply.outer(t,my))@gy
    X1=lambda t:-np.sin(np.multiply.outer(t,mx))@(mx*gx); Y1=lambda t: np.cos(np.multiply.outer(t,my))@(my*gy)
    dx=X(x+a)-X(x-a); dy=Y(x+a)-Y(x-a); l=np.hypot(dx,dy); e1,e2=dx/l,dy/l
    n1,n2=e2,-e1; q=n1*X(x+a)+n2*Y(x+a)
    S=np.hypot(X1(x),Y1(x))
    def e0(sg): return (np.outer(n1,X(x))+sg*np.outer(n2,Y(x))-q[:,None])/(np.cos(sg*x[None,:]-x[:,None])-np.cos(a))
    b=(np.sin(x)/n2)[:,None]**(n-3)*(S*Y(x)/np.sin(x))[None,:]*(e0(1)*e0(-1))**((n-4)/2)
    return dict(b=b,q=q,n1=n1,n2=n2)
def two(b):  # Fourier coeffs of b(x,u)
    c=np.fft.fft2(b)/N**2; return c*np.exp(-1j*x[0]*(m[:,None]+m[None,:]))
def restr(c,s): # b(x,x+s)
    return np.einsum('ij,ij->',np.zeros((1,1)),np.zeros((1,1)))+np.array([np.exp(1j*m*t)@c@np.exp(1j*m*(t+s)) for t in x])
def reduction(o,P):
    a,lam=P['a'],P['lam']; cb=two(o['b']); cl=two(np.log(o['b'])); dcl=1j*m[:,None]*cl
    bp,bm=restr(cb,a),restr(cb,-a); lp,lm=restr(dcl,a),restr(dcl,-a)
    kap=(P['r']-lam*lp.mean()).real
    v=np.exp(tsolve(np.log(bm)-np.log(bp),a)); e=bp*shift(v,a)
    qh=tsolve(2*(kap-P['r'])+lam*(lp-lm),a); sig=shift(qh,a)+P['r']-kap-lam*lp
    return kap,v,qh,e,sig,cb
def toep(f0,f1,P):
    K=P['K']; c0,c1=F(f0),F(f1); idx=np.arange(K)[:,None]-np.arange(K)[None,:]
    g=lambda c: np.where(abs(idx)<N//2-1,c[idx%N],0)
    return g(c0)+g(c1)/P['k'][None,:]
def Lmat(cb,P,pmax=24):
    K,k,lam,G=P['K'],P['k'],P['lam'],P['G']
    A=[np.eye(K),G.copy()]
    for p in range(1,pmax): A.append(2*G@A[-1]-A[-2])
    w=lambda p: 1 if p==0 else 2
    At=[(k[None,:]/k[:,None])**lam*M for M in A]
    L=np.zeros((K,K))
    for p in range(pmax+1):
        B=sum(w(p)*w(q)*cb[p,q].real*At[q] for q in range(pmax+1)); L+=A[p]@(P['ds'][:,None]*B)
    return L
def Rem(gx,gy,P):
    o=objects(gx,gy,P); kap,v,qh,e,sig,cb=reduction(o,P)
    L=Lmat(cb,P); Q=toep(v,1j*v*qh,P); E=toep(e,1j*e*sig,P)
    D=P['ds']-2*(kap-P['r'])/P['k']*np.sin(P['phi'])
    R=L@Q-E*D[None,:]
    return kap,D,R,np.linalg.solve(E,R)
if __name__=="__main__":
    for n,h in [(3,np.sqrt(.6)),(5,np.sqrt(3/7)),(6,np.sqrt(3/8))]:
        P=setup(n,h,330); print("n",n,"L=3 multiplier",P['Z'][3],"d*-2cos+2r sin/k * k^2 sup:",np.max(abs(P['ds']-2*np.cos(P['phi'])+2*P['r']*np.sin(P['phi'])/P['k'])*P['k']**2))
        rng=np.random.default_rng(1); dx=rng.normal(size=6); dy=np.r_[0,rng.normal(size=5)]
        for eps in (.02,.01,.005,.0025):
            gx=np.zeros(6); gx[1]=1; gy=np.zeros(6); gy[1]=1
            kap,D,R,Rt=Rem(gx+eps*.2*dx,gy+eps*.2*dy,P)
            col=(abs(Rt)[:300,:].sum(0)*P['k']**2/eps)
            print(eps,"(kap-r)/eps %.4f"%((kap-P['r'])/eps),"k^2|Rtilde col|/eps max over k in windows",[round(col[i:j].max(),3) for i,j in [(0,5),(5,20),(20,60),(60,120),(120,200),(200,270)]])
