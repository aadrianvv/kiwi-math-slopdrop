"""Exact symbolic replay for the scalar estimates in P-ITERATION.md (requires SymPy)."""
import sympy as s
n,p,t=s.symbols('n p t')
m=lambda n,p:(n+2)*(n+3)*(n*p+3*n+2*p+2)**2/(4*(n+1)*(5*n+6)*(n+p+1)**2)
U=lambda n:1+((n*n-1)*p*p/(n+p)**2)*(1+s.Rational(5,8)*(m(n,p)-m(n,1)))
J=s.cancel((U(n+1)-U(n)*(n+p)**2/(n*(n+2*p)))*32*(n+2)*(n+3)*(n+2*p)*(5*n+6)*(5*n+11)*(n+p+1)**2*(n+p+2)**2/(n*p*p*(p-1)))
poly=s.Poly(s.cancel((1+t)**3*J.subs(p,(1+2*t)/(1+t))),t,n)
assert poly.as_dict() == {(i,j): x for i,row in enumerate([
    [94320,276360,319960,189000,60280,9840,640],
    [283272,807608,900715,509068,154578,23940,1475],
    [247392,680952,720248,381592,107736,15440,880],
    [49728,127264,117156,50624,10648,960,20],
]) for j,x in enumerate(row)}
th=s.Rational(1,3)*(1+2/(n+3)**2)
P=(n+2)*(n-1)/2;Q=n*(3*n-4)/8;T=n*n-1;b=n*n/((n+2)*(5*n+6))
f=P*(s.Rational(47001,100000)-1)+Q*(-s.Rational(6286,10000)+2/(n+3)**2-1)+T*s.Rational(5,8)*(1+(1/th-1)*b)
g=-(720*t**7+285399*t**6+9928842*t**5+142964269*t**4+1041406148*t**3+3890529038*t**2+6497843776*t+2684902368)/(200000*(t+8)**2*(5*t+31)*(t*t+16*t+66))
assert s.cancel(f.subs(n,t+5)-g)==0
print("Both scalar identities replayed.")
