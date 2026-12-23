# Independent numerics, closed-form cases. gmpy2 only.
# P3: paraboloid of revolution 2z=|x|^2-1 in R^3 (p=2,l=0).  C3: circular cylinder |X|=1 times R in R^3.
# P4: paraboloid of revolution times R in R^4 (p=2,l=1), double contour.
import gmpy2, sys, time, math
from gmpy2 import mpc, mpfr, exp, log, factorial
import mpmath as mp
def setp(b): gmpy2.get_context().precision=b; mp.mp.prec=b+20
def cis(a): return mpc(gmpy2.cos(a),gmpy2.sin(a))
_gl={}
def gl(n):
    if n not in _gl:
        # Newton for Legendre nodes at working precision
        xs=[];ws=[]
        for i in range(n):
            x=gmpy2.cos(gmpy2.const_pi()*(mpfr(i)+mpfr(3)/4)/(n+mpfr(1)/2))
            for _ in range(60):
                a,b=mpfr(1),x
                for k in range(2,n+1): a,b=b,((2*k-1)*x*b-(k-1)*a)/k
                d=n*(x*b-a)/(x*x-1); dx=b/d; x-=dx
                if abs(dx)<mpfr(2)**(-gmpy2.get_context().precision*0.55): 
                    break
            a,b=mpfr(1),x
            for k in range(2,n+1): a,b=b,((2*k-1)*x*b-(k-1)*a)/k
            d=n*(x*b-a)/(x*x-1); x-=b/d
            a,b=mpfr(1),x
            for k in range(2,n+1): a,b=b,((2*k-1)*x*b-(k-1)*a)/k
            d=n*(x*b-a)/(x*x-1)
            xs.append(x); ws.append(2/((1-x*x)*d*d))
        _gl[n]=(xs,ws)
    return _gl[n]
def phi(n,p,s,lam,z2,eps):
    # regular solution of 4 s f''+2(2n+p) f'+(lam+z2 s) f=0, f(0)=1
    a,b=mpc(0),mpc(1); S=mpc(1); k=0; big=mpfr(1)
    ls=lam*s; zs=z2*s*s
    while True:
        k+=1; a,b=b,-(ls*b+zs*a)/(2*k*(2*k+2*n+p-2)); S+=b
        m=abs(b)
        if m>big: big=m
        if k>6 and m+abs(a)<eps*big and 4*k*k>abs(ls)+abs(zs): return S
def nodes(K,La,na,dig=70):
    """upper half of Gamma (integrand conj-symmetric): value = 2 Re sum. arc panels so that exponent per half panel<=~na/6"""
    th=2*gmpy2.const_pi()/3; xs,ws=gl(na); P=[]
    pan=max(1,int(float(La/K+2*gmpy2.sqrt(La))*float(th)/2/(na/6))+1)
    for a in range(pan):
        h=th/pan
        for x,w in zip(xs,ws):
            l=La*cis((a+(x+1)/2)*h); P.append((l,l*mpc(0,1)*w*h))
    L=mpfr(na*0.6)*K; m=int(2*(dig*2.31+20)/(na*0.6))+2
    e=cis(th)
    for a in range(m):
        for x,w in zip(xs,ws): P.append(((La+(a+(x+1)/2)*L)*e,e*w*L))
    return P
def wt(l,K,j):
    """e^{l/K} T_j(l) l^{-j-1}/(2 pi i)"""
    t=mpc(1);S=mpc(1)
    for i in range(1,j+1): t*=-l/K/i; S+=t
    return exp(l/K)*S*l**(-j-1)/(mpc(0,2)*gmpy2.const_pi())
