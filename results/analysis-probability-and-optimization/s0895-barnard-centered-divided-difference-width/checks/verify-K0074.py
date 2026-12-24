import sympy as s
y,T=s.symbols('y T'); t=3-2*s.sqrt(2);w=3+2*s.sqrt(2)
S=lambda p:s.expand(sum((-1)**k*s.diff(p,y,2*k)/s.factorial(2*k+1) for k in range(5)))
R=2*y**6+(8-2*t)*y**4+(10-2*t)*y**2+s.Rational(212,105)-4*t/15
A=S(y**7); B=S(R)
assert s.simplify(A-y*(y*y-1)*(y*y-t)*(y*y-w))==0
assert s.simplify(B-2*y*y*(y*y-1)*(y*y-t))==0
P=2*S(y**6)+(8-2*t)*T*S(y**4)+(10-2*t)*T**2*S(y**2)+(s.Rational(212,105)-4*t/15)*T**3
Delta=s.simplify(P.subs(y,s.sqrt(w))/s.diff(A,y).subs(y,s.sqrt(w))-P.subs(y,s.sqrt(t))/s.diff(A,y).subs(y,s.sqrt(t)))
assert s.simplify(Delta.subs(T,1)-1)==0
assert s.simplify(-2*s.diff(Delta,T).subs(T,1)-s.Rational(11,15)*(1-t))==0
assert s.simplify(Delta.subs(T,s.Rational(99,100))-1)==-s.Rational(37031,5000000)+s.Rational(9009,1250000)*s.sqrt(2)
assert (36036**2)*2>37031**2
print('PASS: exact width difference at tau=99/100 is positive')
