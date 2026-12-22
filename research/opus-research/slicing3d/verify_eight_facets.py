"""Exact verification for Theorem 3 (symmetric polytopes in R^3 with at most 8 facets)
and for the finite-dimensional part of Theorem 4 (octahedron).  Rational arithmetic only.

K = [-1,1]^3 minus the two caps {b x1+c x2+d x3 > 1} and its reflection, 1>=b>=c>=d>=0.
With y=1-x the cap is, for tau=b+c+d-1>0,
 I : simplex with legs p,q,r in (0,2]                                   (tau<=2d)
 II: {0<=z<=2, (y1,y2) in mu(z)*triangle(p,q)}, mu(z)=1-(1-lam)z/2, lam in [0,1],
     p=2P/(1+lam), q=2Q/(1+lam), P,Q in (0,1]                            (tau> 2d)
N = 3*int_K xx^T/8,  v=|K|/8=1-s.   Claim: R := (v^5-det N)/s > 0 on the closed parameter box.
(L_K^6 = det N/(27*64*v^5), so R>0 means L_K < L_cube.)
"""
import sympy as sp
from fractions import Fraction as Fr
from itertools import product
from math import comb
y1,y2,z,p,q,r,P,Q,l=sp.symbols('y1 y2 z p q r P Q l')

def tri(i,j):            # int over triangle legs p,q of y1^i y2^j
    return p**(i+1)*q**(j+1)*sp.factorial(i)*sp.factorial(j)/sp.factorial(i+j+2)
def simp(i,j,k):         # int over simplex legs p,q,r
    f=sp.factorial
    return p**(i+1)*q**(j+1)*r**(k+1)*f(i)*f(j)*f(k)/f(i+j+k+3)
mu=1-(1-l)*z/2
def frus(i,j,k):         # int over cap II
    return tri(i,j)*sp.integrate(sp.expand(mu**(i+j+2)*z**k),(z,0,2))

def build(mom):
    e=[(1,0,0),(0,1,0),(0,0,1)]
    m0=mom(0,0,0)
    s=sp.expand(m0/4)
    N=sp.zeros(3)
    for i in range(3):
        for j in range(3):
            t=tuple(a+b for a,b in zip(e[i],e[j]))
            c=m0-mom(*e[i])-mom(*e[j])+mom(*t)       # int_C (1-yi)(1-yj)
            N[i,j]=sp.expand((1 if i==j else 0)-sp.Rational(3,4)*c)
    return s,N

def bern_positive(poly,vars_,box):
    """prove poly>0 on box: exact Bernstein coefficients, bisection."""
    po=sp.Poly(poly,*vars_); deg=[po.degree(x) for x in vars_]
    # move to unit cube
    sub={x:lo+(hi-lo)*x for x,(lo,hi) in zip(vars_,box)}
    po=sp.Poly(sp.expand(poly.subs(sub,simultaneous=True)),*vars_)
    n1,n2,n3=deg
    a={m:Fr(int(c.p),int(c.q)) for m,c in po.terms()}
    B=[[[Fr(0)]*(n3+1) for _ in range(n2+1)] for _ in range(n1+1)]
    for i,j,k in product(range(n1+1),range(n2+1),range(n3+1)):
        B[i][j][k]=sum((c*Fr(comb(i,m[0]),comb(n1,m[0]))*Fr(comb(j,m[1]),comb(n2,m[1]))*Fr(comb(k,m[2]),comb(n3,m[2]))
                        for m,c in a.items() if m[0]<=i and m[1]<=j and m[2]<=k),Fr(0))
    flat={(i,j,k):B[i][j][k] for i,j,k in product(range(n1+1),range(n2+1),range(n3+1))}
    def split(T,ax):
        n=deg[ax]; L={};R={}
        others=[range(deg[t]+1) for t in range(3) if t!=ax]
        for o in product(*others):
            key=lambda i:tuple(list(o[:ax])+[i]+list(o[ax:]))
            col=[T[key(i)] for i in range(n+1)]
            for h in range(n+1):
                L[key(h)]=col[0]; R[key(n-h)]=col[-1]
                col=[(col[i]+col[i+1])/2 for i in range(len(col)-1)]
        return L,R
    stack=[(flat,0)]; done=0; low=None; maxd=0
    while stack:
        T,d=stack.pop(); m=min(T.values())
        if m>0:
            done+=1; low=m if low is None else min(low,m); maxd=max(maxd,d); continue
        cor=min(T[c] for c in product(*[(0,g) for g in deg]))
        assert cor>0,"nonpositive value at a box corner: claim is false"
        assert d<60
        L,R=split(T,d%3); stack+= [(L,d+1),(R,d+1)]
    return done,maxd,low

if __name__=="__main__":
    b,c,d=sp.symbols('b c d',positive=True); tau=b+c+d-1; one={b:1,c:1,d:1}
    # regime I
    s,N=build(simp); D=sp.expand(N.det()); R=sp.expand(sp.cancel(((1-s)**5-D)/s))
    assert sp.expand(R*s-((1-s)**5-D))==0
    print("I : degrees",[sp.degree(R,x) for x in (p,q,r)],"R(2,2,2) =",R.subs({p:2,q:2,r:2}))
    print("    boxes, max depth, lower bound:",*bern_positive(R,(p,q,r),[(0,2)]*3))
    w={p:tau/b,q:tau/c,r:tau/d}
    F=sp.log(D.subs(w))-5*sp.log((1-s).subs(w))
    print("    octahedron: gradient",[sp.simplify(sp.diff(F,x).subs(one)) for x in (b,c,d)],
          "Hessian",sp.hessian(F,(b,c,d)).subs(one).applyfunc(sp.simplify).tolist())
    # regime II: R*s/(P*Q) = num/((1+l)^k) with num polynomial
    s,N=build(frus); D=sp.expand(N.det()); w={p:2*P/(1+l),q:2*Q/(1+l)}
    E=sp.cancel(sp.together((((1-s)**5-D)/(p*q)).subs(w))); num,den=sp.fraction(E)
    k=sp.degree(den,l); cst=sp.cancel(den/(1+l)**k); assert cst.is_number and cst!=0
    num=sp.expand(num/cst)
    print("II: degrees",[sp.degree(num,x) for x in (P,Q,l)],"value at (1,1,0) =",num.subs({P:1,Q:1,l:0}))
    print("    boxes, max depth, lower bound:",*bern_positive(num,(P,Q,l),[(0,1)]*3))
    w={p:tau/b,q:tau/c,l:1-2*d/tau}
    F=sp.log(D.subs(w,simultaneous=True))-5*sp.log((1-s).subs(w,simultaneous=True))
    print("    octahedron: gradient",[sp.simplify(sp.diff(F,x).subs(one)) for x in (b,c,d)],
          "Hessian",sp.hessian(F,(b,c,d)).subs(one).applyfunc(sp.simplify).tolist())
