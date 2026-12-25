"""Floating-point checks (illustrations, not part of the proof) for PROOF.md, at a generic meridian near the circle.
(1) Lemma 1(a): A(x) = T^N[g];  (2) its variation (2.1), used in (3);  (3) Proposition 1: k^2*||column k of the remainder|| stays bounded,
    with a control in which kappa is replaced by r (then it grows like k);  (4) Lemma 4: D kappa for f=cos(2u), cos(4u)."""
import numpy as np
from scipy.special import roots_jacobi, eval_gegenbauer, gammaln
pi=np.pi
def Zg(l,lam,x): return eval_gegenbauer(l,lam,x)/np.exp(gammaln(l+2*lam)-gammaln(2*lam)-gammaln(l+1))
class Mer:
    def __init__(s,a,cx,cy):   # X=cos u+sum cx[m]cos mu, Y=sin u+sum cy[m] sin mu (complex u allowed)
        s.a=a; s.cx=cx; s.cy=cy
    def g(s,u): return (np.cos(u)+sum(c*np.cos(m*u) for m,c in s.cx.items()), np.sin(u)+sum(c*np.sin(m*u) for m,c in s.cy.items()))
    def gp(s,u): return (-np.sin(u)-sum(m*c*np.sin(m*u) for m,c in s.cx.items()), np.cos(u)+sum(m*c*np.cos(m*u) for m,c in s.cy.items()))
    def plane(s,x):
        P=s.g(x+s.a); M=s.g(x-s.a); dx=P[0]-M[0]; dy=P[1]-M[1]; l=np.sqrt(dx*dx+dy*dy)
        n1,n2=dy/l,-dx/l; return n1,n2,n1*P[0]+n2*P[1]
def dd(f,x,e=1e-5): return (f(x+e)-f(x-e))/(2*e)
def setup(M,n):
    lam=(n-2)/2; a=M.a; sa=np.sin(a)
    e0=lambda x,u:(lambda p,g:(p[0]*g[0]+p[1]*g[1]-p[2])/(np.cos(u-x)-np.cos(a)))(M.plane(x),M.g(u))
    # near the zeros use a circle average in u (e0 is analytic)
    def e0s(x,u):
        w=.05*np.exp(2j*pi*(np.arange(16)+.5)/16); return np.mean([e0(x,u+z) for z in w],0).real
    pre=lambda x: np.sin(x)/M.plane(x)[1]
    gf=lambda u:(lambda g,p:(g[0]*p[0]+g[1]*p[1])/np.sin(u))(M.g(u),M.gp(u))
    bN=lambda x,u: pre(x)**(n-1)*(e0s(x,u)*e0s(x,-u))**lam
    b2=lambda x,u: pre(x)**(n-3)*(e0s(x,u)*e0s(x,-u))**(lam-1)*gf(u)
    return lam,bN,b2,gf
def quad(n,kind,x,a,m=400):
    lam=(n-2)/2; al=lam if kind=='N' else lam-1
    s,w=roots_jacobi(m,al,al); w=w/w.sum()
    return np.arccos(np.clip(np.cos(a)*np.cos(x)+np.sin(a)*np.sin(x)*s,-1,1)),w
def Tq(b,kind,phi,xs,n,a,m=400):
    return np.array([(lambda u,w:(phi(u)*b(x,u)*w).sum())(*quad(n,kind,x,a,m)) for x in xs])
def symbols(M,n,G):
    lam,bN,b2,gf=setup(M,n); a=M.a; x=2*pi*np.arange(G)/G+.0123; sa=np.sin(a)
    r=.5*lam*(lam+1)/np.tan(a); out=[]
    for s in (1,-1):
        u=x+s*a; e=1e-4
        dx=lambda f:(f(x+e,u)-f(x-e,u))/(2*e); du=lambda f:(f(x,u+e)-f(x,u-e))/(2*e)
        B=bN(x,u)+s*np.sin(x)*b2(x,u)/sa
        mB=-(lam+1)*dx(bN)-s/sa*(np.sin(x)*((lam+1)*dx(b2)+du(b2))+(2*lam+1)*np.cos(x)*b2(x,u))-lam/np.tan(a)*np.sin(x)*b2(x,u)/sa
        out+=[B,mB/B]
    return x,r,out
def four(f,x):
    G=len(x); m=np.fft.fftfreq(G,1/G).round().astype(int); return m,np.fft.fft(f)/G*np.exp(-1j*m*x[0])
def ev(m,c,x): return np.exp(1j*np.outer(np.atleast_1d(x),m))@c
def reduction(M,n,ks,G=96,xs=np.array([.3,.7,1.1,1.6,2.2,2.8])):
    x,r,(Bp,mp,Bm,mm)=symbols(M,n,G); a=M.a; lam,bN,b2,gf=setup(M,n); lN=lam+1
    kap=r+mp.mean(); m,_=four(Bp,x); sh=np.where(m==0,1,2j*np.sin(m*a)); 
    lv=four(np.log(Bm)-np.log(Bp),x)[1]/sh; lv[m==0]=0
    q=four(2*(kap-r)-mp+mm,x)[1]/sh; q[m==0]=0
    v=lambda y:np.exp(ev(m,lv,y)); qh=lambda y:ev(m,q,y)
    e1=Bp*v(x+a); sig=qh(x+a)+r-kap+mp
    vc=four(v(x),x)[1]; vq=four(v(x)*qh(x)*1j,x)[1]; ec=four(e1,x)[1]; es=four(1j*e1*sig,x)[1]
    bw=[j for j in range(len(m)) if abs(m[j])<=26]; res=[]
    c=(2*np.sin(a))**-lN*np.exp(gammaln(2*lN)-gammaln(lN))
    for k0 in ks:
        k=k0+lN; Q=[(k0+m[j],vc[j]+vq[j]/k) for j in bw]; E=[(k0+m[j],ec[j]+es[j]/k) for j in bw]
        phi=lambda u:sum((cc*(d+lN)**lN*Zg(d,lN,np.cos(u)) for d,cc in Q))
        # Psi: degree l=d+1 in dimension n, k'=d+lN
        Psi=lambda u:sum((-cc*(2*lam+1)/((d+lN)**2-lam**2)*(d+lN)**lN*Zg(d+1,lam,np.cos(u)) for d,cc in Q))
        L=Tq(bN,'N',phi,xs,n,a)+(2*lam+1)/np.sin(a)**2*Tq(b2,'b',Psi,xs,n,a)
        ph=k*a-pi*lN/2; dk=Zg(k0,lN,np.cos(a))*k**lN/c
        S=sum(cc*Zg(d,lN,np.cos(xs)) for d,cc in E)
        R=lambda K:L/c-(dk-2*(K-r)/k*np.sin(ph))*S
        nm=2*c*k**-lN*np.sin(xs)**-lN*np.sin(a)**lN      # envelope of the normalised Gegenbauer polynomial of index k0
        res.append((k0,k*k*(abs(R(kap))/nm).max(),k*k*(abs(R(r))/nm).max()))
    return kap-r,res
if __name__=="__main__":
    for n,a in ((3,np.arccos(np.sqrt(3/7))),(5,np.arccos(np.sqrt(3/9))),(6,np.arccos(.55))):
        M=Mer(a,{2:.01,3:-.008,4:.006},{2:-.007,3:.009,5:.003}); lam,bN,b2,gf=setup(M,n)
        x=np.array([.4,1.,1.9]); # direct first moment of the section
        A=Tq(bN,'N',gf,x,n,a)
        s,w=np.polynomial.legendre.leggauss(300); D=[]
        for xx in x:
            n1,n2,q=M.plane(xx); lo,hi=sorted([-M.g(xx-a)[0]*n2+M.g(xx-a)[1]*n1,-M.g(xx+a)[0]*n2+M.g(xx+a)[1]*n1])
            tau=(hi+lo)/2+(hi-lo)/2*np.sin(pi/2*s); ww=w*(hi-lo)/2*pi/2*np.cos(pi/2*s)
            Xs=q*n1-tau*n2; u=np.arccos(np.clip(Xs,-1,1))
            for _ in range(60): u=u+(M.g(u)[0]-Xs)/np.maximum(np.sin(u),.2)
            rho2=M.g(u)[1]**2-(q*n2+tau*n1)**2; D.append((tau*np.maximum(rho2,0)**((n-2)/2)*ww).sum()/n2)
        # normalisation: ball derivative: 1/ctilde_N with ctilde_N=sin^{-(n-1)}a/B(1/2,lam+1)
        from scipy.special import beta
        ct=np.sin(a)**(-(n-1))/beta(.5,lam+1)
        print("n",n,"(2.3): max|A-direct| =",abs(A-np.array(D)*ct).max())
        kd,res=reduction(M,n,(30,40,60,80,120,160))
        print("   kappa-r =",kd," k^2*remainder [with kappa | with r]:",[(k,float(round(p,2)),float(round(c,2))) for k,p,c in res])
        for mm_ in (2,4):
            t=2e-4; cot=1/np.tan(a); Bw=cot/np.tan(mm_*a)
            # direction f=cos(mu), w=B sin(mu): gamma1=f nu+w nu'
            def mer(t): # f nu + w nu' : X: cos m u cos u - B sin mu sin u ; Y: cos mu sin u + B sin mu cos u
                p,q_=mm_+1,mm_-1
                return Mer(a,{p:t*(1+Bw)/2,q_:t*(1-Bw)/2},{p:t*(1+Bw)/2,q_:t*(-1+Bw)/2})
            K=[(lambda S:S[2][1].mean())(symbols(mer(z),n,64)) for z in (t,-t)]
            print("   D kappa, f=cos %du:"%mm_,(K[0]-K[1])/(2*t)," formula",-.5*lam*(lam-1)*cot*mm_)
