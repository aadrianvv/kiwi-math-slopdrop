from closed import *
PREC=int(sys.argv[1]) if len(sys.argv)>1 else 700
setp(PREC); eps=mpfr(2)**(-PREC)
C1=mpfr(sys.argv[2]) if len(sys.argv)>2 else mpfr(1)/2
class P3:   # paraboloid of revolution, data Y_n |y|^{2k}
    def __init__(s,n,k,p=2,na=80):
        s.n,s.k,s.p=n,k,p; s.K=mpfr(n+2*k+p+1); s.La=C1*s.K**2
        s.N=[]; m=mpfr(1)
        for a in range(1,k+1): m*=-4*a*(a+n+mpfr(p)/2-1)
        for l,w in nodes(s.K,s.La,na):
            s.N.append((l,m*w*wt(l,s.K,k)/phi(n,p,mpfr(1),-l,0,eps)))
    def g(s,R,S):  # G = Re(x1+ix2)^n * g(r^2,|y|^2)
        t=mpc(0)
        for l,w in s.N: t+=w*phi(s.n,s.p,R,-l,0,eps)*phi(s.n,s.p,S,l,0,eps)
        return t.real
    def at(s,x1,x2,z):
        a=gmpy2.sqrt(z*z+x1*x1+x2*x2); return (mpc(x1,x2)**s.n).real*s.g(a-z,a+z)
    def sup(s,A):
        best=0
        for c in (-1,-.7,-.3,0,.3,.6,.9,1):
            for f in ((1,) if s.n<1 else (1,)):
                z=A*mpfr(c); x=gmpy2.sqrt(A*A-z*z)
                best=max(best,abs(x**s.n*s.g(A-z,A+z)))
        return best
class C3:   # unit circular cylinder x R, data Y_n(omega) t^kap
    def __init__(s,n,kap,p=2,na=80):
        s.n,s.kap,s.p=n,kap,p; s.j,s.e=divmod(kap,2); s.K=mpfr(n+kap+1); s.La=C1*s.K**2
        s.N=[(l,(-1)**s.j*gmpy2.factorial(kap)*w*wt(l,s.K,s.j)/phi(n,p,mpfr(1),-l,0,eps)) for l,w in nodes(s.K,s.La,na)]
    def S(s,l,t):   # cos / sin: series
        a=mpc(1);S=mpc(1);i=0;q=-l*t*t;big=mpfr(1)
        while True:
            i+=1;a*=q/((2*i+s.e)*(2*i-1+s.e));S+=a
            if abs(a)>big: big=abs(a)
            if abs(a)<eps*big and 4*i*i>abs(q): return S*t**s.e
    def at(s,x1,x2,t):
        R=x1*x1+x2*x2
        return (mpc(x1,x2)**s.n).real*sum((w*phi(s.n,s.p,R,-l,0,eps)*s.S(l,t) for l,w in s.N),mpc(0)).real
    def sup(s,A):
        best=0
        for c in (0,.3,.6,.9,1):
            t=A*mpfr(c);R=A*A-t*t
            best=max(best,abs(gmpy2.sqrt(R)**s.n*sum((w*phi(s.n,s.p,R,-l,0,eps)*s.S(l,t) for l,w in s.N),mpc(0)).real))
        return best
def lap(F,P,h):
    c=F(*P); s=-2*len(P)*c
    for i in range(len(P)):
        for sg in (1,-1):
            Q=list(P);Q[i]+=sg*h; s+=F(*Q)
    return s/h**2
d=lambda v: "%.2e"%float(v) if abs(v)>1e-300 else "10^%.0f"%(float(gmpy2.log10(abs(v)+mpfr(10)**-9999)))
if __name__=="__main__":
    h=mpfr(10)**-12
    sel=sys.argv[3] if len(sys.argv)>3 else ''
    print("precision bits",PREC,"node test: degree0 functional")
    for cls,lst in ((P3,[(0,1),(1,3),(4,8),(2,15),(20,5),(30,0),(0,20),(5,16),(8,16)]),(C3,[(0,2),(3,5),(4,16),(10,20),(30,3),(2,37),(0,40),(20,20)])):
        for a,b in lst:
            if sel and '%s:%d:%d'%(cls.__name__,a,b) not in sel.split(','): continue
            t0=time.time(); G=cls(a,b); N=a+(2*b if cls is P3 else b)
            if cls is P3:
                y1,y2=mpfr('0.7'),mpfr('-0.45'); s=y1*y1+y2*y2; tr=G.at(y1,y2,(s-1)/2)-(mpc(y1,y2)**a).real*s**b
            else:
                y1,y2=gmpy2.cos(mpfr(1.1)),gmpy2.sin(mpfr(1.1)); t=mpfr('0.6'); tr=G.at(y1,y2,t)-(mpc(y1,y2)**a).real*t**b
            pt=[mpfr('0.35'),mpfr('0.2'),mpfr('0.55')]; v=G.at(*pt); L=lap(G.at,pt,h)
            sp=[G.sup(mpfr(A)) for A in (1,2)]
            print(cls.__name__,"n=%d,%d"%(a,b),"deg",N,"trace err",d(abs(tr)),"val",d(v),"Lap",d(abs(L)),"sup1^(1/N) %.3f sup2^(1/N) %.3f"%tuple(float(x**(mpfr(1)/N)) for x in sp),"%.0fs"%(time.time()-t0),flush=True)
