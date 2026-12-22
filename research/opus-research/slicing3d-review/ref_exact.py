"""Independent exact check for Theorem 3 and 5a.  Rational arithmetic; imports nothing from the author's folder.

Cap C={y in [0,2]^3 : y1/p+y2/q+y3/r<1}, p=tau/b, q=tau/c, r=tau/d.  Monomials are integrated by inclusion-exclusion:
C = T(p,q,r) minus, when r>2, the corner {y3>2} = (0,0,2)+lam*T(p,q,r), lam=1-2/r  (p,q<=2 always).
"""
import sympy as sp, random
from fractions import Fraction as Fr
from math import comb, factorial as f
from itertools import product
p,q,r,P,Q,l=sp.symbols('p q r P Q l')

def T(i,j,k,a,b,c): return a**(i+1)*b**(j+1)*c**(k+1)*sp.Rational(f(i)*f(j)*f(k),f(i+j+k+3))
def capI(i,j,k): return T(i,j,k,p,q,r)
def capII(i,j,k):
    R=2/(1-l)
    return sp.cancel(T(i,j,k,p,q,R)-sum(comb(k,m)*2**(k-m)*T(i,j,m,l*p,l*q,l*R) for m in range(k+1)))
def sN(mom):
    e=((1,0,0),(0,1,0),(0,0,1)); add=lambda *t:tuple(map(sum,zip(*t)))
    s=sp.expand(mom(0,0,0)/4)
    N=sp.Matrix(3,3,lambda i,j:int(i==j)-sp.Rational(3,4)*(mom(0,0,0)-mom(*e[i])-mom(*e[j])+mom(*add(e[i],e[j]))))
    return s,N.applyfunc(sp.expand)
def bernstein_min(poly,gens):
    """minimum Bernstein coefficient on [0,1]^3 (tensor conversion one axis at a time)"""
    po=sp.Poly(poly,*gens); deg=[po.degree(g) for g in gens]
    a={m:Fr(int(c.p),int(c.q)) for m,c in po.terms()}
    for ax in range(3):
        n=deg[ax]; b={}
        for m,c in a.items():
            for i in range(m[ax],n+1):
                k=m[:ax]+(i,)+m[ax+1:]; b[k]=b.get(k,Fr(0))+c*Fr(comb(i,m[ax]),comb(n,m[ax]))
        a=b
    full=[a.get(m,Fr(0)) for m in product(*(range(d+1) for d in deg))]
    k=min(range(len(full)),key=full.__getitem__)
    return deg,len(full),full[k],list(product(*(range(d+1) for d in deg)))[k]

# ---- direct exact moments of the polytope K(b,c,d) for random rational data (no cap formula) ----
def direct(b,c,d):
    """v and N by exact 1-d/2-d reduction: vertices by brute force, fan triangulation of facets from 0."""
    H=[(1,0,0),(0,1,0),(0,0,1),(b,c,d)]; H=[tuple(map(Fr,h)) for h in H]; H+= [tuple(-x for x in h) for h in H]
    det=lambda u,v,w:u[0]*(v[1]*w[2]-v[2]*w[1])-u[1]*(v[0]*w[2]-v[2]*w[0])+u[2]*(v[0]*w[1]-v[1]*w[0])
    V=set()
    for i in range(8):
        for j in range(i):
            for k in range(j):
                D=det(H[i],H[j],H[k])
                if D==0: continue
                A=[H[i],H[j],H[k]]
                x=tuple(det(*[tuple(Fr(1) if t==s else A[t0][t] for t in range(3)) for t0 in range(3)])/D for s in range(3))
                if all(sum(a*y for a,y in zip(h,x))<=1 for h in H): V.add(x)
    vol=Fr(0); M=[[Fr(0)]*3 for _ in range(3)]
    for h in H:
        F=[x for x in V if sum(a*y for a,y in zip(h,x))==1]
        if len(F)<3: continue
        ctr=tuple(sum(x[i] for x in F)/len(F) for i in range(3))
        # edges of the facet: pairs on a second common facet plane with all points on one side
        for a in range(len(F)):
            for bb in range(a):
                u,w=F[a],F[bb]
                sg=[det(ctr if 0 else x,u,w) for x in F]
                if all(t>=0 for t in sg) or all(t<=0 for t in sg):
                    on=[x for x,t in zip(F,sg) if t==0]
                    if len(on)!=2: raise ValueError('degenerate')
                    t=[ctr,u,w]; D=abs(det(*t)); vol+=D/6
                    S=[sum(x[i] for x in t) for i in range(3)]
                    for i in range(3):
                        for j in range(3): M[i][j]+=D/6*(sum(x[i]*x[j] for x in t)+S[i]*S[j])/20
    return vol/8,[[3*M[i][j]/8 for j in range(3)] for i in range(3)]

if __name__=="__main__":
    sI,NI=sN(capI); sII,NII=sN(capII)
    random.seed(7); cnt=[0,0]
    while min(cnt)<60:
        b,c,d=sorted((Fr(random.randint(1,60),60) for _ in range(3)),reverse=True); t=b+c+d-1
        if t<=0: continue
        v,N=direct(b,c,d); S=lambda x:sp.Rational(x.numerator,x.denominator)
        if t<=2*d: cnt[0]+=1; sub={p:S(t/b),q:S(t/c),r:S(t/d)}; s0,N0=sI,NI
        else: cnt[1]+=1; sub={p:S(t/b),q:S(t/c),l:S(1-2*d/t)}; s0,N0=sII,NII
        assert sp.sympify(S(v)-1+s0.subs(sub))==0
        assert all(sp.sympify(S(N[i][j])-N0[i,j].subs(sub))==0 for i in range(3) for j in range(3))
    print('cap formulas = direct integration, exact, cases I/II:',cnt)
    D=sp.expand(NI.det()); R,rem=sp.div(sp.Poly(sp.expand((1-sI)**5-D),p,q,r),sp.Poly(sI,p,q,r)); assert rem.is_zero
    R=sp.expand(R.as_expr().subs({p:2*p,q:2*q,r:2*r},simultaneous=True))
    print('I  degrees, #coeffs, min Bernstein coeff, index:',*bernstein_min(R,(p,q,r)))
    D2=sp.expand(NII.det()); E=sp.factor(sp.cancel(((1-sII)**5-D2)/(p*q)))
    E=sp.together(E.subs({p:2*P/(1+l),q:2*Q/(1+l)},simultaneous=True)); num,den=sp.fraction(sp.cancel(E))
    k=sp.degree(den,l); cst=sp.cancel(den/(1+l)**k); assert cst.is_number and cst>0
    print('II (1+l)-power',k,'; degrees, #coeffs, min Bernstein coeff, index:',*bernstein_min(sp.expand(num/cst),(P,Q,l)))
    # Hessian at the octahedron from exact values of F through second order (series along lines)
    e=sp.symbols('e')
    for name,s0,N0,par in (('I',sI,D,lambda b,c,d,t:{p:t/b,q:t/c,r:t/d}),('II',sII,D2,lambda b,c,d,t:{p:t/b,q:t/c,l:1-2*d/t})):
        def quad(u):
            b,c,d=[1+e*x for x in u]; t=b+c+d-1; sb=par(b,c,d,t)
            G=sp.cancel(sp.together(N0.subs(sb,simultaneous=True)))/sp.cancel(sp.together((1-s0).subs(sb,simultaneous=True)))**5
            g0=G.subs(e,0); g1=sp.diff(G,e).subs(e,0); g2=sp.diff(G,e,2).subs(e,0)
            return sp.nsimplify(g0),sp.simplify(g1/g0),sp.simplify(g2/g0-(g1/g0)**2)
        I=sp.eye(3); q1=[quad(I.row(i)) for i in range(3)]
        H=sp.Matrix(3,3,lambda i,j:q1[i][2] if i==j else (quad(I.row(i)+I.row(j))[2]-q1[i][2]-q1[j][2])/2)
        print(name,'value',q1[0][0],'gradient',[x[1] for x in q1],'Hessian',H.tolist())
