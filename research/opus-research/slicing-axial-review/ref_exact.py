"""Referee: exact checks, written independently of ../slicing-axial/verify.py.
u=m+1 and p are symbols throughout (all real u>=2, p>=0). Variables: X=phi(end)=1-l=1/w, W=X^u."""
import sympy as sp
from flint import arb, ctx
u,p,X=sp.symbols('u p X',positive=True); v=sp.symbols('v'); W=sp.Symbol('W',positive=True)
R=sp.Rational
def dX(f): return sp.diff(f,X)+sp.diff(f,W)*u*W/X          # d/dX with W=X^u
c1,c2=u*p+1,(u+2)*p+1
A=(c1-W)/u; Ap=(c2-W*X**2)/(u+2)
# T: ansatz with unknown coefficients, solved from dT/dX = -(p+1-X)^2 X^(u-1) and T(X=1)=p^3/3
a0,a1,a2,k=sp.symbols('a0 a1 a2 k')
T=k-W*(a0+a1*X+a2*X**2)
eq=sp.Poly(sp.expand((dX(T)+(p+1-X)**2*W/X)*X/W),X).coeffs()
s=sp.solve(eq,[a0,a1,a2],dict=True)[0]; T=T.subs(s)
T=T.subs(k,sp.solve(T.subs({X:1,W:1})-p**3/3,k)[0])
for f,g in ((A,-W/X),(Ap,-W*X)):                            # dA/dX=-X^m, dA'/dX=-X^(m+2)
    assert sp.simplify(dX(f)-g)==0 and sp.simplify(f.subs({X:1,W:1})-p)==0
print("closed forms of A, A', T valid for every real u (derivative + value at l=0)")
# Q = w^(2u+4) * u(u+2)... B*A*A'*T  with B=(m+3)/A - m X^2/A' - t^2/T
num=sp.expand(sp.cancel(((u+2)*Ap*T-(u-1)*X**2*A*T-(p+1-X)**2*A*Ap)*u*(u+2)))
P=sp.Poly(num,W,X)
q={(2-a,4-b):sp.factor(c) for (a,b),c in P.terms()}         # exponent of w: (2-a)u+(4-b)
print("exponents (alpha,beta) meaning w^(alpha u+beta):",sorted(q))
for e in sorted(q): print("  ",e,sp.factor(q[e]))
def coefs(expr):
    n,d=sp.fraction(sp.together(sp.factor(expr).subs(u,v+2)))
    return sp.Poly(sp.expand(n),p,v),sp.Poly(sp.expand(d),p,v)
def sign(expr):
    """+1/-1 if numerator and denominator have coefficients of one sign in (p,v=u-2); None otherwise"""
    if sp.simplify(expr)==0: return 0
    n,d=coefs(expr); sg=1
    for z in (n,d):
        c=z.coeffs()
        if all(x>0 for x in c): pass
        elif all(x<0 for x in c): sg=-sg
        else: return None
    return sg
ex=lambda e:e[0]*u+e[1]
order=[(0,1),(1,0),(1,1),(1,3)]
print("signs in Q4 (None = indefinite):")
for e in [(0,2),(1,2),(1,4),(2,2),(2,3),(2,4)]:
    print("  ",e,"q:",sign(q[e])," q*prod:",sign(q[e]*sp.prod([ex(e)-ex(o) for o in order])))
# exponent order 1<2<=u<u+1<u+2<u+3<u+4<=2u+2<2u+3<2u+4 holds exactly for u>=2
for r in range(5):
    val=sp.factor(sum(c*sp.prod([ex(e)-ex(o) for o in order[:r]]) for e,c in q.items()))
    print("Q%d(1) ="%r,val," sign",sign(val))
val=sp.factor(sum(c*ex(e)*sp.prod([ex(e)-ex(o) for o in order]) for e,c in q.items()).subs(p,0))
print("Q4'(1) at p=0 =",val,"sign",sign(val))
# l=1 family
A1,Ap1,T1=[f.subs({X:0,W:0}) for f in (A,Ap,T)]
g=(u+2)*sp.diff(A1,p)/A1-(u-1)*sp.diff(Ap1,p)/Ap1-sp.diff(T1,p)/T1
print("dG/dp =",sp.factor(g))
# G(0)>=0
print("J(cone,p=0) =",sp.simplify(3*T1.subs(p,0)/A1.subs(p,0)**3),"* (u/(u+2))^(u-1)")
# junction identity in Case B: (log G)'(h1-) with phi=f, phi'=d, kappa=-f, kappa'=kd
f,d,kd,m=sp.symbols('f d kd m')
assert sp.simplify((1-1/m)*d/f+(d-kd)/(m*2*f)-(d/f-(d+kd)/(2*m*f)))==0; print("junction identity ok")
# Lemma 2, odd N, ball arithmetic; every odd N from 5 to 1001, then the tail bound
ctx.prec=100
def gap(N):
    f=arb.pi()/N; P=f.cos(); l=f.sin(); q=(1+P+P*P)/3+l*l*(4-P)/18
    return q*q, arb(2*N)/3*l*P*(q-(1+2*P*P)/6)
for N in (3,5,7,9,11): a,b=gap(N); print("Lemma 2, N=%d:"%N,a.str(8),b.str(8), "holds" if a<b else "FAILS")
assert all(gap(N)[0]<gap(N)[1] for N in range(5,1002,2))
f2=(arb.pi()/11)**2
# (1-2f^2/3)(1+c f^2), c=2*(1/2-f^2/24)*(1-f^2/2)/3
c=2*(arb(1)/2-f2/24)*(1-f2/2)/3
print("tail N>=11: c >=",c.str(8)," lower bound of rhs:",(arb.pi()/3*(1-2*f2/3)*(1+c*f2)).str(8))
print("EXACT CHECKS DONE")
