# elliptic sections, p=2: r0=1, A=(1,1+D). Own method: separation in elliptic coordinate mu (r=sqrt(D) sinh mu),
# diagonalising the angular band matrix (constant in mu) with flint and Taylor series for the radial factor.
from closed import *
import flint
from flint import acb_mat,acb,arb,fmpz
def a2m(z):
    def f(x):
        m,e=x.mid().man_exp(); return mpfr(int(m))*gmpy2.exp2(int(e)) if int(e)<2**30 else mpfr(0)
    return mpc(f(z.real),f(z.imag))
def m2a(z):
    z=mpc(z)
    def f(x):
        if x==0: return arb(0)
        m,e=x.as_mantissa_exp(); return arb(fmpz(int(m)))*arb(2)**int(e)
    return acb(f(z.real),f(z.imag))
class Mode:
    """u for one (lam,ze), data cos n theta (cls 'c') or sin n theta ('s'); u(r0)=Y"""
    def __init__(s,lam,ze,n,D,cls='c',J=None,prec=400,mumax=None):
        flint.ctx.prec=prec; s.lam,s.ze,s.n,s.D,s.cls=lam,ze,n,D,cls
        J=J or int(n+2*float(abs(gmpy2.sqrt(lam*D)))+44)
        s.ks=[k for k in range(n%2,J+1,2) if not(cls=='s' and k==0)]; N=len(s.ks); ix={k:i for i,k in enumerate(s.ks)}
        M=[[mpc(0)]*N for _ in range(N)]
        for k in s.ks:
            c=ix[k]; M[c][c]+=-k*k-lam*D/2
            for k2,al in ((k+2,-lam*D/4-mpc(0,1)*ze*D*(k+1)/2),(k-2,-lam*D/4-mpc(0,1)*ze*D*(1-k)/2)):
                sg=1
                if k2<0: k2=-k2; sg=1 if cls=='c' else -1
                if k2 in ix: M[ix[k2]][c]+=sg*al
        A=acb_mat([[m2a(v) for v in row] for row in M])
        E,R=A.eig(right=True,algorithm='approx')
        e=acb_mat(N,1); e[ix[n],0]=acb(1)
        co=R.solve(e,algorithm='approx') if False else R.solve(e)
        s.E=[a2m(v) for v in E]; s.R=[[a2m(R[i,j]) for j in range(N)] for i in range(N)]; s.co=[a2m(co[i,0]) for i in range(N)]
        s.par=(n%2) if cls=='c' else 1-(n%2)    # rho parity
        s.mu0=gmpy2.asinh(1/gmpy2.sqrt(D)); s.T=int(60+3*float(gmpy2.sqrt(abs(lam)*D)*2+abs(ze)*D*4))+int(prec*0.15)
        T=s.T
        # q(mu)=lam D sinh^2 - ze^2 D^2 sinh^2 cosh^2 ; coefficients of mu^{2i}
        q=[mpc(0)]; f=mpfr(1)
        for i in range(1,T):
            f*=(2*i-1)*2*i; q.append(lam*D*mpfr(4)**i/2/f-ze*ze*D*D*mpfr(16)**i/8/f)
        s.ser=[]
        qt=mpfr(2)**-(prec+20); IQ=max(i for i in range(1,T) if i<3 or abs(q[i])*4**i>qt)   # drop negligible q_i
        for a in s.E:
            c=[mpc(1)]; big=mpfr(1); pw=mpfr(1)
            for m in range(T-1):
                t=-a*c[m]
                for i in range(1,min(m,IQ)+1): t+=q[i]*c[m-i]
                d=2*m+s.par; c.append(t/((d+1)*(d+2)))
                pw*=4; v=abs(c[-1])*pw            # terms at mu=2
                if v>big: big=v
                if m>40 and v+abs(c[-2])*pw/4+abs(c[-3])*pw/16<qt*big and d*d>4*abs(a): break
            s.ser.append(c)
        s.r0v=[s.rad(j,s.mu0) for j in range(N)]
    def rad(s,j,mu):
        x=mu*mu; t=mpc(0)
        for c in reversed(s.ser[j]): t=t*x+c
        return t*(mu if s.par else 1)
    def u(s,mu):
        g=[s.co[j]*s.rad(j,mu)/s.r0v[j] for j in range(len(s.ks))]
        return [sum((s.R[i][j]*g[j] for j in range(len(g))),mpc(0)) for i in range(len(g))]
    def U(s,X1,X2):   # elliptic cylinder section value
        D=s.D; b=X1*X1+X2*X2-D; R=(b+gmpy2.sqrt(b*b+4*D*X1*X1))/2; r=gmpy2.sqrt(R) 
        th=gmpy2.atan2(X2/gmpy2.sqrt(R+D),X1/r if r>0 else gmpy2.sqrt(1-min(mpfr(1),X2*X2/D)))
        uu=s.u(gmpy2.asinh(r/gmpy2.sqrt(D))); f=gmpy2.cos if s.cls=='c' else gmpy2.sin
        return sum((v*f(k*th) for v,k in zip(uu,s.ks)),mpc(0))
    def H(s,x1,x2,z,eps):   # elliptic paraboloid value / c_n
        D=s.D
        F=lambda R:(x1*x1/R+x2*x2/(R+D)-R-2*z)
        # cubic root by Newton from bracket
        lo,hi=mpfr(10)**-60,mpfr(100)
        for _ in range(60):
            m=(lo+hi)/2 if hi/lo<4 else gmpy2.sqrt(lo*hi)
            if F(m)>0: lo=m
            else: hi=m
        R=(lo+hi)/2
        for _ in range(8): R-=F(R)/(-x1*x1/R**2-x2*x2/(R+D)**2-1)
        r=gmpy2.sqrt(R); y1,y2=x1/r,x2/gmpy2.sqrt(R+D); S=y1*y1+y2*y2; uu=s.u(gmpy2.asinh(r/gmpy2.sqrt(D)))
        c={s.n:mpc(1)}; k=s.n
        a=lambda k:-(s.lam-mpc(0,1)*s.ze*(2*k+2))/((2*k+2)*(2*k+4))
        for k in range(s.n,s.ks[-1],2): c[k+2]=c[k]*a(k)
        for k in range(s.n-2,-1,-2): c[k]=c[k+2]/a(k)
        t=mpc(0)
        for v,k in zip(uu,s.ks):
            w=mpc(y1,y2)**k; w=w.real if s.cls=='c' else w.imag
            if s.ze==0: f=a2m((-m2a(s.lam)*m2a(S)/4).hypgeom_0f1(acb(k+1)))
            else: f=phi(k,2,S,s.lam,s.ze**2,eps)
            t+=v*c[k]*f*w
        return t
