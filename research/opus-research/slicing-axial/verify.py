"""Exact checks for PROOF.md (sympy).  python verify.py   (about a minute)"""
import sympy as sp
p,u,w,v=sp.symbols('p u w v',positive=True)
c1=u*p+1; c2=(u+2)*p+1
# --- (V1) closed forms of A_m, A_{m+2}, T, for phi=1 on [0,p], 1-(t-p) on [p,p+1-1/w], u=m+1
t,x=sp.symbols('t x',positive=True)
def Tform(W):   # W stands for w^{-u}
    return p**3/3+p**2/u+2*p/(u*(u+1))+2/(u*(u+1)*(u+2))-W*((p+1)**2/u-2*(p+1)/(w*(u+1))+1/(w**2*(u+2)))
for m in range(1,6):
    U=m+1; X=1/w
    A=lambda k: p+sp.integrate((1-t)**k,(t,0,1-X))
    TT=p**3/3+sp.integrate(sp.expand((p+t)**2*(1-t)**m),(t,0,1-X))
    assert sp.simplify(A(m)-((c1-w**-u)/u).subs(u,U))==0
    assert sp.simplify(A(m+2)-((c2-w**(-u-2))/(u+2)).subs(u,U))==0
    assert sp.simplify(TT-Tform(w**-u).subs(u,U))==0
print("V1 closed forms: ok")
# --- (V2) coefficients of Psi.  Treat Y=w^u as an independent symbol.
Xs,Ws=sp.symbols('X W',positive=True)      # X=1/w, W=w^{-u}
# Psi=(u+2)[u c2-(u-1)c1 X^2-W X^2] T-(p+1-X)^2 (c1-W)(c2-W X^2)
DEN=u*(u+1)*(u+2)
P=sp.Poly(sp.expand(sp.cancel(sp.expand(DEN*Tform(Ws).subs(w,1/Xs)))*(u+2)*(u*c2-(u-1)*c1*Xs**2-Ws*Xs**2)-DEN*(p+1-Xs)**2*(c1-Ws)*(c2-Ws*Xs**2)),Ws,Xs)
co={(2-a,4-b):sp.factor(c/DEN) for (a,b),c in P.terms()}   # Psi*w^(2u+4)=sum co[a,b] w^(a u+b)
g=p**3*u*(u+1)-3*p**2*(u+1)-3*p*(u+2)-3
claimed={
 (0,1):-2*(p+1)/(u+1), (0,2):2*(p+1)**2/u, (1,0):u*c1,
 (1,1):-2*(p+1)*c1*(u**2+2*u-1)/(u+1),
 (1,2):(u-1)*((p**3*u*(u+1)*(3*u+8)+3*p**2*(u+1)*(2*u**2+7*u+4)+3*p*(3*u**2+10*u+8)+9*u+12))/(3*u*(u+1)),
 (1,3):2*(p+1)*(u**2+u-1)*c2/(u+1), (1,4):-(p+1)**2*(u+1)*c2,
 (2,2):None, (2,3):2*(p+1)*c1*c2, (2,4):(u-1)*c2*g/(3*(u+1))}
assert set(co)==set(claimed), sorted(co)
for k,c in claimed.items():
    if c is not None: assert sp.simplify(co[k]-c)==0,k
def positive(expr):  # all coefficients nonnegative, constant term positive, in p and v=u-2
    q=sp.Poly(sp.expand(expr.subs(u,v+2)),p,v); return all(c>0 for c in q.coeffs()) and q.eval({p:0,v:0})>0
N22=sp.cancel(-co[(2,2)]*3*u*(u+1)/c1); assert positive(sp.expand(N22))
print("V2 coefficients and signs: ok")
print("   coefficient of w^(2u+2): -(up+1)*(",sp.collect(sp.expand(N22),p),")/(3u(u+1))")
# --- (V3) successive elimination of the exponents 1, u, u+1, u+3
Ex=lambda k:k[0]*u+k[1]
def value(S,extra=1):   # value at w=1 of prod_{e in S}(w d/dw - e) applied to Q
    return sp.factor(sum(c*sp.prod([Ex(k)-Ex(i) for i in S])*(Ex(k) if extra=='d' else 1) for k,c in co.items()))
def coefpos(x):  # x = p^a * (ratio with positive coefficients in p, v=u-2)
    n,d=sp.fraction(sp.factor(x)); n=sp.Poly(sp.expand(n.subs(u,v+2)),p,v); d=sp.Poly(sp.expand(d.subs(u,v+2)),p,v)
    sg=1 if d.coeffs()[0]>0 else -1
    return all(sg*c>0 for c in d.coeffs()) and all(sg*c>0 for c in n.coeffs())
order=[(0,1),(1,0),(1,1),(1,3)]
for r in range(5):
    x=value(order[:r])
    print("V3 stage",r,"value at w=1:",x)
    assert x==0 or coefpos(x)
x=sp.factor(value(order,'d').subs(p,0)); print("V3 last stage, derivative at w=1, p=0:",x); assert coefpos(x)
assert value(order).subs(p,0)==0 and sp.factor(value(order)/p).subs({p:1,u:3})>0
# --- (V4) the untruncated profiles
D=u*(u+1)*(u+2)*p**3+3*(u+1)*(u+2)*p**2+6*(u+2)*p+6
lhs=3*(u*(u+1)*p**2+2*(u+1)*p+2)*(u*p+1)*((u+2)*p+1)-(3*u*p+1)*D
assert sp.expand(lhs-2*(u-1)*p*(u*(u+1)*p**2-3*p-3))==0
print("V4 cone profiles: ok")
# --- (V5) planar constants (interval arithmetic)
from mpmath import iv, mpf
iv.dps=30
def side(n):   # q^2  and  4*(n/6)*l*p*(q-(1+2p^2)/6)
    f=iv.pi/n; P=iv.cos(f); l=iv.sin(f)
    q=(1+P+P*P)/3+(1-P*P)*(4-P)/18
    return q*q, 4*iv.mpf(n)/6*l*P*(q-(1+2*P*P)/6)
for n in (5,7,9):
    a,b=side(n); assert a.b<b.a; print("V5 n =",n,":",float(a.b),"<",float(b.a))
f2=(iv.pi/11)**2
assert (iv.pi/3*(1-iv.mpf('0.3821')*f2)).a>1
print("ALL CHECKS PASSED")
