"""Exact spot checks of what quadric-order/PROOF.md quotes from aldazrender: the intertwining H_1 T = T O_1 (p=2, Y=z^n)
and Lemma 8 (moments).  sympy, a few seconds."""
import sympy as sp
la,ze,z,w,s,ta=sp.symbols('lambda zeta z w s tau')   # y1=(z+w)/2, y2=(z-w)/(2i), |y|^2=zw
N=5
def phi(n,p,M):
    c=[sp.Integer(1)]
    for k in range(1,M+1):
        c.append(sp.expand((-la*c[k-1]-(ze**2*c[k-2] if k>1 else 0))/(4*k*(k+n+sp.Rational(p,2)-1))))
    return c
def c(n,p):
    r=sp.Integer(1); j=n%2
    while j<n: r*=-(la-sp.I*ze*(2*j+p))/((2*j+p)*(2*j+p+2)); j+=2
    return r
def T(k): # T e^{ik th}
    b=z**k if k>=0 else w**(-k)
    return c(abs(k),2)*b*sum(a*(z*w)**i for i,a in enumerate(phi(abs(k),2,N)))
d1=lambda f: sp.diff(f,z)+sp.diff(f,w)
ok=True
for n in range(-3,4):
    L=d1(d1(T(n)))+ze**2*((z+w)/2)**2*T(n)
    # O_1 = -la cos^2 + 2 i ze( -1/2 sin2th d_th - 1/2 cos 2th ) on e^{in th}
    # -1/2 sin2th*(in) = -(n/4)(e^{2i}-e^{-2i}) ; -1/2 cos2th = -(1/4)(e^{2i}+e^{-2i})
    R=-la*(T(n)/2+T(n+2)/4+T(n-2)/4)+2*sp.I*ze*(-sp.Rational(n+1,4)*T(n+2)+sp.Rational(n-1,4)*T(n-2))
    P=sp.Poly(sp.expand(L-R),z,w)
    ok&=all(sp.expand(v)==0 for (a,b),v in P.terms() if a+b<=2*N+abs(n)-4)
print("intertwining p=2, n=-3..3:",ok)
ok=True
for p in(1,2,3):
  for n in range(0,2 if p==1 else 3):
    for k in range(3):
      for ka in range(5):
        Kk=n+2*k+ka+p+1; tot=0
        ph=phi(n,p,k+2*ka+2)
        for e in range(ka//2+1):
            f=s**k*ta**ka
            for _ in range(k+2*e): f=sp.expand(-(4*s*sp.diff(f,s,2)+2*(2*n+p)*sp.diff(f,s)+s*sp.diff(f,ta,2)))
            m=sp.diff(f,ta,ka-2*e).subs({s:0,ta:0}) if ka-2*e else f.subs({s:0,ta:0})
            ok&=abs(m)<=8**(k+2*e)*Kk**(2*k+2*e+ka)
            g=0
            for i,a in enumerate(ph):
                P=sp.Poly(a,la,ze)
                for (x,y),v in P.terms():
                    if x==k+2*e and y<=ka-2*e: g+=v*s**i*ta**(ka-2*e-y)/sp.factorial(ka-2*e-y)
            tot+=m*g
        ok&=sp.expand(tot-s**k*ta**ka)==0
print("Lemma 8 (identity and bound):",ok)
