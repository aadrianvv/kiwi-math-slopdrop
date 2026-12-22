"""Parabola x line, wall x^2=2z+1 (r0=1): x=r xi, z=(xi^2-r^2)/2.  Data xi^(n+2k) t^kap.
 poly()  : exact polynomial Fischer solution, evaluated at rational points (Taylor extraction at lam=zeta=0)
 G()     : the double-contour solution of Prop. 9 (own quadrature), high precision
Checks: poly() against linear algebra; G trace; harmonicity of G (finite differences); G-poly; growth in N."""
import mpmath as mp, sympy as sp, sys, math
from fractions import Fraction as Fr
from functools import lru_cache
def moments(n,k,kap,p=1):
    """m_e from the definition, by exact word recursion on s^a tau^b (coefficients only)"""
    out=[]
    for e in range(kap//2+1):
        d={(k,kap):Fr(1)}
        for _ in range(k+2*e):
            o={}
            for (a,b),v in d.items():
                c=-Fr(4*a*(a-1)+2*(2*n+p)*a)*v
                if c: o[(a-1,b)]=o.get((a-1,b),0)+c
                if b>1: o[(a+1,b-2)]=o.get((a+1,b-2),0)-v*b*(b-1)
            d=o
        out.append((k+2*e,kap-2*e,d.get((0,kap-2*e),Fr(0))*math.factorial(kap-2*e)))
    return out
# ---- truncated bivariate series in lam^j w^i, w=zeta^2 (zeta-odd part only from exp)
def mul(A,B,J,I):
    C={}
    for (a,b),v in A.items():
        for (c,d),w in B.items():
            if a+c<=J and b+d<=I: C[(a+c,b+d)]=C.get((a+c,b+d),0)+v*w
    return C
def series(sg,n,x,J,I):   # f''=(sg lam - zeta^2 x^2) f, f~x^n
    f=[{(0,0):Fr(1)}]; tot={(0,0):Fr(1)}; q=x*x; pw=Fr(1)
    for m in range(1,J+2*I+1):
        g={}
        for (a,b),v in f[m-1].items():
            if a+1<=J: g[(a+1,b)]=g.get((a+1,b),0)+sg*v
        if m>1:
            for (a,b),v in f[m-2].items():
                if b+1<=I: g[(a,b+1)]=g.get((a,b+1),0)-v
        dn=2*m*(2*m+2*n-1); g={c:v/dn for c,v in g.items()}; f.append(g); pw*=q
        for c,v in g.items(): tot[c]=tot.get(c,0)+v*pw
    return tot
@lru_cache(None)
def inv1(n,J,I):
    A=series(1,n,Fr(1),J,I); B={}
    for a in range(J+1):
        for b in range(I+1):
            s=Fr(1 if a==b==0 else 0)
            for (c,d),v in A.items():
                if (c,d)!=(0,0) and c<=a and d<=b: s-=v*B[(a-c,b-d)]
            B[(a,b)]=s
    return B
def poly(n,k,kap,xi,r,t):
    J,I=k+2*(kap//2),kap//2
    P=mul(mul(series(1,n,r,J,I),inv1(n,J,I),J,I),series(-1,n,xi,J,I),J,I); tot=Fr(0)
    for j,i,m in moments(n,k,kap):
        tot+=m*sum(P.get((j,b),0)*t**(i-2*b)/math.factorial(i-2*b) for b in range(i//2+1))
    return tot*(r*xi)**n
# ---- contour
def ser(lam,z2,sg,n,x):
    a0,a1=mp.mpc(0),mp.mpc(1); s=mp.mpc(1); q=x*x; pw=mp.mpf(1); k=0; eps=mp.mpf(10)**(-mp.mp.dps)
    while True:
        k+=1; a0,a1=a1,(sg*lam*a1-z2*a0)/(2*k*(2*k+2*n-1)); pw*=q; T=a1*pw; s+=T
        if k>6 and abs(T)<eps and abs(a0*pw)<eps: break
    return s
def nodes(La,K,deg):
    xs=GL[deg]; pts=[]; th=2*mp.pi/3; na=max(6,int(mp.sqrt(La)/2))
    for a in range(na):
        for x,w in xs:
            g=-th+(a+(x+1)/2)*2*th/na; l=La*mp.expj(g); pts.append((l,1j*l*w*th/na))
    L=mp.mpf(4)*K*mp.mpf(mp.mp.dps)*mp.log(10)/20
    for a in range(10):
        for x,w in xs:
            s=La+(a+(x+1)/2)*L
            for sg in (1,-1): pts.append((s*mp.expj(sg*th),sg*mp.expj(sg*th)*w*L/2))
    return pts
GL={}
def gl(deg):
    if deg not in GL:
        import numpy as np
        x0,_=np.polynomial.legendre.leggauss(deg); out=[]
        for x in x0:
            x=mp.mpf(float(x))
            for _ in range(5):
                p0,p1=mp.mpf(1),x
                for m in range(2,deg+1): p0,p1=p1,((2*m-1)*x*p1-(m-1)*p0)/m
                dp=deg*(x*p1-p0)/(x*x-1); x-=p1/dp
            out.append((x,2/((1-x*x)*dp*dp)))
        GL[deg]=out
def G(n,k,kap,pts,C1=2,deg=24,nz=None):
    gl(deg); K=mp.mpf(n+2*k+kap+2); La=C1*K*K; N=nodes(La,K,deg); ms=moments(n,k,kap)
    tot=[mp.mpc(0)]*len(pts)
    if kap==0: zs=[(mp.mpf(0),mp.mpf(1))]
    else:
        nz=nz or int(6*K); nz+=nz%2; zs=[(K*mp.expjpi(mp.mpf(2*a+1)/nz),mp.mpf(1)/nz) for a in range(nz//2)]  # z->-z symmetry
    for l,dl in N:
        E=mp.exp(l/K)*dl/(2j*mp.pi); TT={}
        for j,i,m in ms:
            TT[j]=mp.fsum((-l/K)**a/mp.factorial(a) for a in range(j+1))*l**(-j-1)*E
        for z,wz in zs:
            z2=z*z; D=ser(l,z2,1,n,mp.mpf(1))
            co=sum(mp.mpf(m.numerator)/m.denominator*TT[j]*z**(-i) for j,i,m in ms)*wz/D
            for q,(xi,r,t) in enumerate(pts):
                e=mp.exp(z*t)+((-1)**kap*mp.exp(-z*t)) if kap else mp.mpf(1)
                tot[q]+=co*ser(l,z2,1,n,r)*ser(l,z2,-1,n,xi)*(r*xi)**n*e
    return tot
def par(x,z):
    rho=mp.sqrt(x*x+z*z); r=mp.sqrt(rho-z); xi=mp.sqrt(rho+z); return (xi if x>=0 else -xi, r)
if __name__=="__main__":
    from t2_poly import fischer
    x,z,t=sp.symbols('x z t')
    for n,k,kap in ((0,1,0),(0,2,0),(1,0,2),(0,1,2),(0,0,4),(1,1,2)):
        h=fischer(x**2-2*z-1,x**(n+2*k)*t**kap,(x,z,t),max(2,n+2*k+kap))
        for xi,r,tt in ((Fr(3,5),Fr(1,3),Fr(2,7)),(Fr(1,2),Fr(5,3),Fr(-1,3))):
            v=h.subs({x:sp.Rational(xi*r),z:sp.Rational((xi*xi-r*r)/2),t:sp.Rational(tt)}) if h.free_symbols else h
            assert Fr(int(v.p),int(v.q))==poly(n,k,kap,xi,r,tt)
    print("poly() == linear algebra, 6 monomials x 2 points")
    print("growth of the polynomial solution, data xi^(2k) t^kap: max over grid |x|,|z|<~1,|t|<=1 of |h|, and ^(1/N)")
    grid=[(a,b,c) for a in (Fr(0),Fr(1,2),Fr(1)) for b in (Fr(0),Fr(1,2),Fr(1)) for c in (Fr(0),Fr(1))]
    for fam,L in (("t^0",[(k,0) for k in (1,2,4,8,12,16,24)]),("xi^0",[(0,q) for q in (2,4,8,12,16,20,24)]),("mixed",[(q//2,q) for q in (2,4,6,8,10,12)])):
        for k,kap in L:
            N=2*k+kap; v=max(abs(poly(0,k,kap,*g)) for g in grid); lv=float(mp.log(mp.mpf(v.numerator)/v.denominator))
            print("  %-5s N=%2d  log|h|=%8.3f  |h|^(1/N)=%7.3f  /N: %.4f"%(fam,N,lv,math.exp(lv/N),math.exp(lv/N)/N))
