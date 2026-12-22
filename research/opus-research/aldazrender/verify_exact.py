"""Exact (sympy) checks of the algebra in PROOF.md.  Run: python verify_exact.py
1  confocal-paraboloid form of Delta+zeta^2 (p=1,2,3)
2  intertwining H_i T = T O_i, coefficientwise in y, symbolic lambda, zeta (p=1,2,3,4)
3  the Bessel-type equations for Phi_n and Theta_n and the constants alpha_n, beta_n
4  interpolation identity q^k tau^kap = sum m_{j,i} g_{j,i}, with the bound on m
5  confocal-ellipsoid form of Delta (p=2,3)
"""
import sympy as sp, itertools, random
lam,ze=sp.symbols('lambda zeta')
I=sp.I
random.seed(1)

def check1(p):
    r=sp.symbols('r',positive=True); y=sp.symbols('y1:%d'%(p+1),real=True)
    de=[0]+[sp.Rational(k*k+2,3) for k in range(1,p)]
    d=[r**2+e for e in de]
    X=[sp.sqrt(d[i])*y[i] for i in range(p)]; q=sum(v*v for v in y); Z=(q-r**2)/2
    xs=sp.symbols('x1:%d'%(p+1)); z=sp.symbols('z')
    F=sum((i+2)*xs[i]**(i+2) for i in range(p))*z+z**3+sp.prod(xs)*z+xs[0]**2
    sub=dict(zip(xs,X)); sub[z]=Z
    LF=(sum(sp.diff(F,v,2) for v in xs)+sp.diff(F,z,2)+ze**2*F).subs(sub,simultaneous=True)
    h=F.subs(sub,simultaneous=True)
    W=sp.sqrt(sp.prod(d))/r
    L=lambda i,j,f: y[i]*sp.diff(f,y[j])-y[j]*sp.diff(f,y[i])
    b=[r**2/di for di in d]
    op=sp.diff(W*sp.diff(h,r),r)/W+sum(b[i]*(sp.diff(h,y[i],2)+ze**2*y[i]**2*h) for i in range(p))
    op+=sum(r**2/(d[i]*d[j])*L(i,j,L(i,j,h)) for i in range(p) for j in range(i+1,p))+ze**2*r**2*h
    dens=r**2*(1+sum(y[i]**2/d[i] for i in range(p)))
    for _ in range(3):
        pt={r:sp.Rational(random.randint(1,9),4),ze:sp.Rational(random.randint(-5,5),3)}
        pt.update({v:sp.Rational(random.randint(-9,9),5) for v in y})
        assert sp.simplify((op-dens*LF).subs(pt))==0
    print("1 ok, p =",p)

def harmonics(p,n,y):
    mons=[m for m in itertools.product(range(n+1),repeat=p) if sum(m)==n]
    cs=sp.symbols('c0:%d'%len(mons)); f=sum(c*sp.prod([v**e for v,e in zip(y,m)]) for c,m in zip(cs,mons))
    lap=sp.Poly(sp.expand(sum(sp.diff(f,v,2) for v in y)),*y)
    sol=sp.solve(lap.coeffs(),cs,dict=True) if not lap.is_zero else [{}]
    f=f.subs(sol[0]) if sol else f
    free=[c for c in cs if f.has(c)]
    return [sp.expand(sp.diff(f,c)) for c in free]

def phi(n,p,q,N):
    c=[sp.Integer(1)]
    for k in range(1,N+1):
        c.append(sp.expand(-(lam*c[k-1]+(ze**2*c[k-2] if k>1 else 0))/(4*k*(k+n+sp.Rational(p,2)-1))))
    return sum(c[k]*q**k for k in range(N+1))
def cn(n,p):
    c=sp.Integer(1); l=n-2
    while l>=0:
        c*=-(lam-I*ze*(2*l+p))/((2*l+p)*(2*l+p+2)); l-=2
    return sp.expand(c)

def decompose(f,deg,p,y):
    """homogeneous f of degree deg -> dict n: harmonic part h_n, f=sum |y|^{deg-n} h_n"""
    q=sum(v*v for v in y); out={}
    # peel using Gauss: solve f = h_deg + q g
    lap=lambda g: sp.expand(sum(sp.diff(g,v,2) for v in y))
    def proj(g,m):   # harmonic projection of homogeneous degree m
        res=g; term=g; k=1; co=sp.Integer(1); den=1
        while 2*k<=m:
            term=lap(term)
            den*= -1*2*k*(2*m+p-2-2*k)
            res+= q**k*term/den if den!=0 else 0
            k+=1
        return sp.expand(res)
    g=sp.expand(f); m=deg
    while m>=0 and g!=0:
        if p==1 and m>=2: h=sp.Integer(0)
        else: h=proj(g,m)
        out[m]=h; g=sp.cancel(sp.expand(g-h)/q) if m>=2 else 0
        g=sp.expand(g); m-=2
    return out

def check2(p,nmax,N=4):
    y=sp.symbols('y1:%d'%(p+1)); q=sum(v*v for v in y); eps=sp.symbols('e')
    def trunc(f,deg):
        P=sp.Poly(sp.expand(f),*y); return sp.expand(sum(c*sp.prod([v**e for v,e in zip(y,m)]) for m,c in P.terms() if sum(m)<=deg))
    for n in range(nmax+1):
        for Y in harmonics(p,n,y):
            for i in range(p):
                T=cn(n,p)*Y*phi(n,p,q,N+2)
                lhs=sp.diff(T,y[i],2)+ze**2*y[i]**2*T
                # O_i Y = 2 i zeta (X_i d_i + 1/2)(Y|X|^{a-n}) on |X|=1, 2 i zeta a = -lam - i zeta p
                # = 2iz X_i d_iY + (2iz(a-n)) X_i^2 Y + iz Y, homogenized
                A=-lam-I*ze*p-2*I*ze*n
                parts={}
                for coef,f,dg in ((2*I*ze,y[i]*sp.diff(Y,y[i]),n),(A,y[i]**2*Y,n+2),(I*ze,Y,n)):
                    for m,hh in decompose(sp.expand(f),dg,p,y).items(): parts[m]=parts.get(m,0)+coef*hh
                rhs=sum(cn(m,p)*hh*phi(m,p,q,N+2) for m,hh in parts.items())
                assert trunc(lhs-rhs,n+2*N-2)==0,(p,n,i)
        print("2 ok, p,n =",p,n)

def check3():
    q=sp.symbols('q'); N=9
    for p in (1,2,3,5):
        for n in range(0,4):
            f=phi(n,p,q,N); s=2*n+p; mu=s-2
            Ph=sp.expand(4*sp.diff(f,q,2)+ze**2*f); al=(lam**2+ze**2*s**2)/sp.Integer(s*(s+2))
            d=sp.Poly(sp.expand(Ph-al*phi(n+2,p,q,N)),q)
            assert all(sp.expand(d.coeff_monomial(q**k))==0 for k in range(N-2))
            if n>=2:
                Th=mu*(mu-2)*f+4*mu*q*sp.diff(f,q)+q**2*Ph
                d=sp.Poly(sp.expand(Th-mu*(mu-2)*phi(n-2,p,q,N)),q)
                assert all(sp.expand(d.coeff_monomial(q**k))==0 for k in range(N-2))
    print("3 ok")

def check4():
    q,t=sp.symbols('q tau')
    for p in (1,2,3):
        for n in range(3):
            for k in range(4):
                for ka in range(6):
                    P=lambda f:4*q*sp.diff(f,q,2)+2*(2*n+p)*sp.diff(f,q)+q*sp.diff(f,t,2)
                    N=k+ka+1; ph=sp.expand(phi(n,p,q,N))
                    ex=sum(ze**i*t**i/sp.factorial(i) for i in range(ka+1))
                    G=sp.Poly(sp.expand(ph*ex),lam,ze); tot=0; K=n+2*k+ka+p+1
                    for e in range(ka//2+1):
                        j=k+2*e; i=ka-2*e; f=q**k*t**ka
                        for _ in range(j): f=sp.expand(-P(f))
                        m=sp.diff(f,t,i).subs({q:0,t:0}) if i else f.subs({q:0,t:0})
                        assert abs(m)<=8**j*K**(2*k+2*e+ka)
                        tot+=m*G.coeff_monomial(lam**j*ze**i)
                    assert sp.expand(tot-q**k*t**ka)==0,(p,n,k,ka)
    print("4 ok")

def check5(p):
    r=sp.symbols('r',positive=True); th=sp.symbols('t1:%d'%p); de=[0]+[sp.Rational(k*k+2,3) for k in range(1,p)]
    X=sp.symbols('X1:%d'%(p+1)); w=sp.symbols('w1:%d'%(p+1))
    F=sum((i+1)*X[i]**(i+2) for i in range(p))+sp.prod(X)+X[0]**3*X[-1]
    d=[r**2+e for e in de]; sub={X[i]:sp.sqrt(d[i])*w[i] for i in range(p)}
    u=F.subs(sub,simultaneous=True); W=sp.sqrt(sp.prod(d))/r
    L=lambda i,j,f: w[i]*sp.diff(f,w[j])-w[j]*sp.diff(f,w[i])
    op=sp.diff(W*sp.diff(u,r),r)/W+sum(r**2/(d[i]*d[j])*L(i,j,L(i,j,u)) for i in range(p) for j in range(i+1,p))
    V=sum(r**2*w[i]**2/d[i] for i in range(p))
    LF=sum(sp.diff(F,v,2) for v in X).subs(sub,simultaneous=True)
    pts={2:[(sp.Rational(3,5),sp.Rational(-4,5)),(sp.Rational(5,13),sp.Rational(12,13))],3:[(sp.Rational(2,3),sp.Rational(-1,3),sp.Rational(2,3)),(sp.Rational(2,7),sp.Rational(3,7),sp.Rational(6,7))]}[p]
    for P in pts:
        s={r:sp.Rational(7,4),**dict(zip(w,P))}
        assert sp.simplify((op-V*LF).subs(s))==0
    print("5 ok, p =",p)

for p in (1,2,3): check1(p)
check2(1,1); check2(2,4); check2(3,3); check2(4,2,3)
check3(); check4(); check5(2); check5(3)
print("ALL EXACT CHECKS PASSED")
