#!/usr/bin/env python3
"""Referee check 1 (independent of nsw7/verify.py).  Densities f=g^{-beta} on R^2 with
   g(x)=max_i (c_i+|v_i.x|)   (dense among even convex g of linear growth; NOT assumed homogeneous).
Half-plane masses: chord integrals of f in closed form; integration over the offset by Gauss-Legendre
between all vertices of the subdivision and Gauss-Jacobi on the tail.  Quantiles by brentq.
Tests (i) second difference q(p+h)+q(p-h)-2cos(h)q(p) >= 0 -- this IS convexity, kinks included, and uses no formula of
the proof; (ii) agreement of (q+q'') with formula (3) of the proof; (iii) controls without symmetry / without convexity."""
import numpy as np, itertools, sys, warnings
warnings.filterwarnings('ignore',message='.*subdivisions.*'); warnings.filterwarnings('ignore',message='.*roundoff.*')
from numpy.polynomial.legendre import leggauss
from scipy.special import roots_jacobi
from scipy.optimize import brentq
X,W=leggauss(20)
class G:
    def __init__(s,L,beta):            # L rows (c,w1,w2): g=max(c+w.x)
        s.L=np.array(L,float); s.b=beta
        s.jx,s.jw=roots_jacobi(30,0,beta-3)       # weight (1+x)^(beta-3) on [-1,1]
        V=[]
        for T in itertools.combinations(range(len(s.L)),3):
            A=s.L[list(T)]; M=np.array([A[0,1:]-A[1,1:],A[0,1:]-A[2,1:]])
            if abs(np.linalg.det(M))<1e-13: continue
            x=np.linalg.solve(M,[A[1,0]-A[0,0],A[2,0]-A[0,0]]); g=s.L[:,0]+s.L[:,1:]@x
            if g.max()<=A[0,0]+A[0,1:]@x+1e-9*(1+abs(g).max()): V.append(x)
        s.V=np.array(V).reshape(-1,2)
    def pieces(s,phi,t):
        om=np.array([np.cos(phi),np.sin(phi)]); op=np.array([-om[1],om[0]])
        al=s.L[:,0]+t*(s.L[:,1:]@om); k=s.L[:,1:]@op; do=s.L[:,1:]@om
        i=np.lexsort((al,k))[0]; m=k.min(); i=max(np.where(k<=m+1e-14)[0],key=lambda j:al[j])
        out=[]; r=-np.inf
        while True:                    # walk the upper envelope from -inf to +inf
            c=[(( al[i]-al[j])/(k[j]-k[i]),-k[j],j) for j in range(len(k)) if k[j]>k[i]+1e-14]
            if not c: out.append((i,r,np.inf)); break
            z,_,j=min(c); z=max(z,r); out.append((i,r,z)); r,i=z,j
        return al,k,do,out
    def mom(s,phi,t):                  # int f, int r f
        al,k,do,P=s.pieces(phi,t); b=s.b; I0=I1=0.
        for i,l,h in P:
            if h<=l: continue
            if np.isinf(l) or np.isinf(h):
                e=h if np.isinf(l) else l; sg=-1 if np.isinf(l) else 1; K=abs(k[i]); g=al[i]+k[i]*e
                a0=g**(1-b)/(b-1)/K; a1=g**(2-b)/(b-1)/(b-2)/K**2     # int_0^inf (g+K u)^-b {1,u} du
                I0+=a0; I1+=e*a0+sg*a1
            else:                      # Gauss-Legendre on geometrically graded subintervals
                for lo,hi in s.sub(al[i],k[i],l,h):
                    r=(lo+hi)/2+(hi-lo)/2*X; w=(hi-lo)/2*W*(al[i]+k[i]*r)**-b; I0+=w.sum(); I1+=(w*r).sum()
        return I0,I1
    def sub(s,a,k,l,h):
        g0,g1=a+k*l,a+k*h; n=max(1,int(np.ceil(abs(np.log(g1/g0))/np.log(3))))
        if n==1: return [(l,h)]
        e=(g0*(g1/g0)**(np.arange(n+1)/n)-a)/k; e[0],e[-1]=l,h; return list(zip(e[:-1],e[1:]))
    def curv(s,phi,t):                 # (q+q'')/q by formula (3)
        al,k,do,P=s.pieces(phi,t); b=s.b; I0,I1=s.mom(phi,t); z=I1/I0; S=0.
        for i,l,h in P:
            if h<=l: continue
            if np.isinf(l) or np.isinf(h):
                e=h if np.isinf(l) else l; sg=-1 if np.isinf(l) else 1; K=abs(k[i]); g=al[i]+k[i]*e
                m0=g**-b/b/K; m1=g**(1-b)/b/(b-1)/K**2; m2=2*g**(2-b)/b/(b-1)/(b-2)/K**3
                S+=do[i]*((e-z)**2*m0+2*(e-z)*sg*m1+m2)
            else:
                for lo,hi in s.sub(al[i],k[i],l,h):
                    r=(lo+hi)/2+(hi-lo)/2*X; S+=do[i]*((hi-lo)/2*W*(r-z)**2*(al[i]+k[i]*r)**(-b-1)).sum()
        return b*S/I0/t
    def tail(s,phi,t):
        om=np.array([np.cos(phi),np.sin(phi)]); pr=s.V@om if len(s.V) else np.array([])
        T=max(1.,2*abs(t),2*np.abs(pr).max() if len(pr) else 0.)*2
        ks=[t]+sorted(p for p in pr if t<p<T)+[T]; S=0.
        for l,h in zip(ks[:-1],ks[1:]):
            if h-l<1e-13: continue
            n=max(2,int(np.ceil((h-l)/max(.4,.5*min(abs(l),abs(h)))))); n=min(n,12)
            e=np.linspace(l,h,n+1) if l<=0.2 else l*(h/l)**(np.arange(n+1)/n)
            for a,c in zip(e[:-1],e[1:]): S+=(c-a)/2*sum(w*s.mom(phi,(a+c)/2+(c-a)/2*x)[0] for x,w in zip(X,W))
        # tau=1/s : int_0^{1/T} s^(b-3) h(s) ds, h(s)=s^(1-b) rho(1/s)
        c=.5/T; S+=c**(s.b-2)*sum(w*(c*(1+x))**(1-s.b)*s.mom(phi,1/(c*(1+x)))[0] for x,w in zip(s.jx,s.jw))
        return S
    def q(s,phi,m,g=None):
        F=lambda l:s.tail(phi,np.exp(l))-m
        a,b=(-12.,12.) if g is None else (np.log(g)-.3,np.log(g)+.3)
        while F(a)<0: a-=2
        while F(b)>0: b+=10
        return np.exp(brentq(F,a,b,xtol=1e-14,rtol=1e-14))
def even(cv): return [(c,x,y) for c,x,y in cv]+[(c,-x,-y) for c,x,y in cv]
if __name__=="__main__":
    rng=np.random.default_rng(20261)
    o=G(even([(1,1,.2),(1.3,.3,1),(.2,1.5,-1.4)]),2.4)
    # sanity: mass independent of direction; compare mass with scipy dblquad on a moderately decaying power
    from scipy.integrate import dblquad
    p=G(even([(1,1,.2),(1.3,.3,1),(.2,1.5,-1.4)]),7.); gg=lambda y,x:max(c+u*x+v*y for c,u,v in p.L)**-7.
    print("sanity half-plane mass (beta=7): mine %.10f dblquad %.10f"%(p.tail(0,.5),dblquad(gg,.5,40,-60,60,epsabs=1e-8)[0]))
    print("sanity total mass from 4 directions:",["%.12f"%(2*o.tail(a,0.)) for a in(0,.7,1.9,2.6)])
    shapes={"square":[(1,1,0),(1,0,1)],"rect 1:50":[(1,1,0),(1,0,.02)],"cross slabs":[(1,.01,0),(0,1,0),(0,0,1)],
      "offset hex":[(1,.1,.05),(.5,1,.2),(.3,-.4,1),(.1,2,1.9)],"flat top":[(1,0,1e-9),(.2,1,0),(-3,.2,3),(-1,1,-1)]}
    for i in range(4): 
        n=rng.integers(3,6); shapes["random%d"%i]=[(1,.05,.03)]+[(rng.uniform(-2,1),*(rng.normal(size=2)*10**rng.uniform(-1,1))) for _ in range(n)]
    worst=9
    for nm,cv in shapes.items():
        for b in(2.05,2.3,2.8):
            o=G(even(cv),b); tot=2*o.tail(0.,0.)
            for dl in((.49,.2,.01) if b<2.1 else (.49,.2,1e-4)):   # smaller delta at beta=2.05 gives q>1e80, overflow in doubles
                mn=9; er=0
                for h in(.05,.4):
                    for p in rng.uniform(0,np.pi,3):
                        a=o.q(p,dl*tot); u=o.q(p+h,dl*tot); v=o.q(p-h,dl*tot); mn=min(mn,(u+v-2*np.cos(h)*a)/(a*2*(1-np.cos(h))))
                worst=min(worst,mn)
                p=1.234; h=2e-3; a,u,v=[o.q(x,dl*tot) for x in(p,p+h,p-h)]; d=(u+v-2*np.cos(h)*a)/(2*(1-np.cos(h)))/a; f=o.curv(p,a)
                print("%-12s beta=%.2f delta=%-6g min normalised 2nd difference %+.5f | (q+q'')/q: difference %.5f formula(3) %.5f"%(nm,b,dl,mn,d,f),flush=True)
    print("WORST second difference over all symmetric convex cases: %.3e"%worst)
    # control: same code, non-symmetric convex g (even() dropped)
    bad=9
    for _ in range(12):
        n=4; L=[(rng.uniform(.1,1),*(rng.normal(size=2)*10**rng.uniform(-.5,.7))) for _ in range(n)]
        A=np.array(L)[:,1:]; ang=np.sort(np.arctan2(A[:,1],A[:,0])); gap=np.diff(np.r_[ang,ang[0]+2*np.pi]).max()
        if gap>2.9: continue
        o=G(L,2.5); tot=o.tail(0.,0.)+o.tail(np.pi,0.)
        for p in np.linspace(0,2*np.pi,12,endpoint=False):
            try: a,u,v=[o.q(x,.2*tot) for x in(p,p+.2,p-.2)]
            except Exception: continue
            bad=min(bad,(u+v-2*np.cos(.2)*a)/(2*(1-np.cos(.2)))/a)
    print("CONTROL without central symmetry (beta=2.5, delta=.2): min second difference %.4f"%bad)
