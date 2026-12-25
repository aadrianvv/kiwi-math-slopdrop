"""Exact checks (sympy) of the explicit fields in PROOF.md; n = 2,3,4."""
import sympy as sp
def L(u,X,al):
    d=sum(sp.diff(u[i],X[i]) for i in range(len(X)))
    return [sp.simplify(sum(sp.diff(ui,x,2) for x in X)+al*sp.diff(d,x)) for ui,x in zip(u,X)]
for n in (2,3,4):
    X=sp.symbols('x1:%d'%(n+1),real=True); a=sp.symbols('a1:%d'%(n+1),positive=True); s=sp.symbols('s',positive=True)
    # Theorem 1: nu=3/4, coefficient 1/(1-2nu)=-2, u = x_n grad h, h harmonic with pole (0,...,0,-s)
    r2=sum(x**2 for x in X[:-1])+(X[-1]+s)**2
    h0=sp.log(r2)/2 if n==2 else r2**sp.Rational(2-n,2)
    h=sp.diff(h0,X[-1])
    print(n,'harmonic:',sp.simplify(sum(sp.diff(h,x,2) for x in X)),'Lame at nu=3/4:',L([X[-1]*sp.diff(h,x) for x in X],X,-2))
    # Theorem 2: ellipsoid
    q=1-sum((x/b)**2 for x,b in zip(X,a)); sg=a[0]**-2/sum(b**-2 for b in a)
    print(n,'ellipsoid:',L([q]+[0]*(n-1),X,-1/sg))
    # eigenfields of the ball: (1-|x|^2) grad H, H homogeneous harmonic of degree k, sigma=k/(n+2k-2)
    for k,H in ((1,X[0]),(2,X[0]*X[1]),(3,X[0]**3-3*X[0]*X[1]**2)):
        R=1-sum(x**2 for x in X)
        print(n,k,'ball:',L([R*sp.diff(H,x) for x in X],X,-sp.Rational(n+2*k-2,k)))
