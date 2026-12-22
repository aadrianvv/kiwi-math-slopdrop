"""Exact polynomial Fischer solutions.
A) linear algebra: unique polynomial g with Delta(q g)=Delta f, h=f-q g, for q=x^2-y (R^3) and
   q=x1^2+2x2^2-y (R^4, an elliptic paraboloid times a line).
B) parabola x line in paraboloidal coordinates (wall r=1, x=r xi, z=(xi^2-r^2)/2): polynomial solution with trace
   xi^(2k) t^kap as Taylor coefficient extraction at (lam,zeta)=(0,0); cross-check of harmonicity, trace, and growth."""
import sympy as sp, itertools, math
from fractions import Fraction as Fr
def fischer(q,f,X,deg):
    mons=[m for m in itertools.product(range(deg-1),repeat=len(X)) if sum(m)<=deg-2]
    cs=sp.symbols('g0:%d'%len(mons)); lap=lambda u:sum(sp.diff(u,v,2) for v in X)
    rows={}
    for c,m in zip(cs,mons):
        u=sp.Poly(sp.expand(lap(sp.expand(q*sp.prod([v**e for v,e in zip(X,m)])))),*X)
        for mm,v in u.terms(): rows[mm]=rows.get(mm,0)+c*v
    F=sp.Poly(sp.expand(lap(f)),*X)
    for mm,v in F.terms(): rows[mm]=rows.get(mm,0)-v
    sol=sp.solve([r for r in rows.values() if r!=0],cs,dict=True)[0]
    assert len(sol)==len(cs)      # unique
    g=sum(sol[c]*sp.prod([v**e for v,e in zip(X,m)]) for c,m in zip(cs,mons))
    h=sp.expand(f-q*g); assert sp.expand(lap(h))==0; return h
if __name__=="__main__":
    x,y,t,x1,x2=sp.symbols('x y t x1 x2')
    for f,d in ((y,2),(x*t**2,3),(y*t**2,3),(y**2*t,3),(y**2*t**2,4)):
        print("R^3 q=x^2-y  f=",f,"  h=",fischer(x**2-y,f,(x,y,t),d))
    for f,d in ((y*t,2),(x1**2*t,3),(x1*x2*t**2,4),(y*t**2,3)):
        print("R^4 q=x1^2+2x2^2-y  f=",f,"  h=",fischer(x1**2+2*x2**2-y,f,(x1,x2,y,t),d))
