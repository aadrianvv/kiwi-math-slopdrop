"""Independent symbolic test of Lemma 2 (own formulation, no code shared with the author).
p=2: complex coordinates a=y1+i y2, b=y1-i y2; H_1=(da+db)^2+z^2 (a+b)^2/4, H_2=-(da-db)^2-z^2(a-b)^2/4.
Sphere side: theta-operators O_1=-lam cos^2 - i z( sin2t d_t + cos2t ), O_2=-lam sin^2 + i z( sin2t d_t+cos2t ),
computed here from omega_i grad_i directly, acting on e^{int}, n any integer.
p=1: O=-lam.  p=3: zonal/generic harmonics through m-weights, a=y1+iy2,b=y1-iy2,c=y3, H_3=dc^2+z^2c^2,
where O_3=-lam c^2+2iz(c grad_3+(1-3c^2)/2) with grad_3 the tangential gradient component.
All identities are checked for every power of y up to the truncation degree, lam and z symbolic."""
import sympy as sp
L,z=sp.symbols('L z'); I=sp.I
def phi(n,p,N):
    f=[sp.Integer(1)]
    for k in range(1,N+1):
        f.append(sp.expand(-(L*f[k-1]+(z**2*f[k-2] if k>1 else 0))/(4*k*(k+n+sp.Rational(p,2)-1))))
    return f
def cn(n,p):
    c=sp.Integer(1)
    for m in range(n%2,n,2): c*=-(L-I*z*(2*m+p))/sp.Integer((2*m+p)*(2*m+p+2))
    return c
N=7
# polynomials in (a,b) as dict
def add(d,k,v): d[k]=sp.expand(d.get(k,0)+v)
def T2(n):
    m=abs(n); f=phi(m,2,N); c=cn(m,2); d={}
    for k in range(N+1): d[(k+(n if n>0 else 0),k+(-n if n<0 else 0))]=sp.expand(c*f[k])
    return d
def H2(d,s):   # s=+1 : H_1 ; s=-1 : H_2   ((da +- db)^2 = daa + dbb +- 2dab)
    o={}
    for (i,j),v in d.items():
        for (e,co) in (((-2,0),i*(i-1)),((0,-2),j*(j-1)),((-1,-1),2*s*i*j)):
            if co: add(o,(i+e[0],j+e[1]),s*co*v)
        for (e,co) in (((2,0),1),((0,2),1),((1,1),2*s)): add(o,(i+e[0],j+e[1]),s*z**2*co*v/4)
    return o
for n in range(-6,7):
    for s in (1,-1):
        lhs=H2(T2(n),s)
        # cos^2=(2+e^{2it}+e^{-2it})/4 ; sin2t*(in)+cos2t = ((n+1)e^{2it}+(1-n)e^{-2it})/2
        co={n:-L/2, n+2:s*(-L/4-I*z*sp.Rational(n+1,2)), n-2:s*(-L/4-I*z*sp.Rational(1-n,2))}
        rhs={}
        for m,v in co.items():
            for k,w in T2(m).items(): add(rhs,k,v*w)
        lim=abs(n)+2*N-4
        for k in set(lhs)|set(rhs):
            if sum(k)<=lim: assert sp.expand(lhs.get(k,0)-rhs.get(k,0))==0,(n,s,k)
print("p=2 ok, n=-6..6, both directions")
for n in (0,1):
    f=phi(n,1,N); y=sp.symbols('y'); F=sum(c*y**(2*k+n) for k,c in enumerate(f))
    G=sp.Poly(sp.expand(sp.diff(F,y,2)+z**2*y**2*F+L*F),y)
    assert all(sp.expand(G.coeff_monomial(y**k))==0 for k in range(2*N-2))
print("p=1 ok")
# p=3, weight m=0..2: sectoral/zonal harmonics Y=a^m Q(c,ab); direction 3; sphere side by projection
a,b,c=sp.symbols('a b c')
lap=lambda f: sp.expand(4*sp.diff(f,a,b)+sp.diff(f,c,2)); R2=a*b+c**2
def harm(n,m):
    # a^m * sum_j q_j c^{n-m-2j}(ab)^j
    f=0;q=sp.Integer(1)
    for j in range((n-m)//2+1):
        e=n-m-2*j; f+=q*a**m*c**e*(a*b)**j
        q=-q*e*(e-1)/(4*(j+1)*(j+1+m))
    assert lap(f)==0; return sp.expand(f)
def coords(F,m,deg):   # F (homog. pieces of degree <=deg, same parity) on the sphere -> coefficients on harm(n,m)
    P=sp.expand(F); out={}
    # restrict to sphere: write in c only after a^m factored: ab=1-c^2
    f=sp.expand(sp.cancel(P/a**m).subs(b,(1-c**2)/a)); f=sp.Poly(f,c)
    for n in range(deg,m-1,-1):
        if (n-deg)%2: continue
        h=sp.Poly(sp.expand(sp.cancel(harm(n,m)/a**m).subs(b,(1-c**2)/a)),c)
        t=sp.expand(f.coeff_monomial(c**(n-m))/h.coeff_monomial(c**(n-m))); out[n]=t
        f=sp.Poly(sp.expand(f.as_expr()-t*h.as_expr()),c)
    assert f.is_zero or all(sp.expand(x)==0 for x in f.coeffs()); return out
N3=4
def T3(n,m):
    f=phi(n,3,N3); return cn(n,3)*harm(n,m)*sum(f[k]*R2**k for k in range(N3+1))
for m in range(3):
    for n in range(m,m+4):
        Y=harm(n,m)
        sph=sp.expand(-L*c**2*Y+2*I*z*(c*(sp.diff(Y,c)-n*c*Y)+sp.Rational(1,2)*(1-3*c**2)*Y))
        co=coords(sph,m,n+2); F=T3(n,m)
        d=sp.Poly(sp.expand(sp.diff(F,c,2)+z**2*c**2*F-sum(v*T3(k,m) for k,v in co.items())),a,b,c)
        for mon,v in d.terms():
            if sum(mon)<=n+2*N3-4: assert sp.expand(v)==0,(m,n,mon)
print("p=3 direction 3 ok, m=0..2, n=m..m+3")
