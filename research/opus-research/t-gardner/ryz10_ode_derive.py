from sympy import *
s=symbols('s',positive=True); w=Function('w')(s); v=Function('v')(s); W=symbols('W')
o=s*w
e=Rational(1,2)*(1-s**2)*diff(o,s)**2-o**2-Rational(1,2)*diff((1-s**2)*o**2/s,s)
def pq(f): return ((1-s**2)*diff(f,s,2)-s*diff(f,s)+f, f-s*diff(f,s))
p,q=pq(o); P,Q=pq(e)
N=simplify(expand((P+2*Q+2*p*q+q*q).doit()))
N=expand(N)
print(N)
N2=expand(N.subs(diff(w,s,3),diff(v,s,2)).subs(diff(w,s,2),diff(v,s)).subs(diff(w,s),v))
print(factor(collect(N2,w)))
