"""Exact check of the fundamental matrix (Theorem B) and P1 finite elements for axisymmetric cones (floating point, illustration).
1) V below solves the Lame system away from 0.
2) lam0 = eigenvalue nearest 0 outside the cone {theta<=eps}."""
import numpy as np, scipy.linalg as sl, sympy as sp
for n in ((3,4,5) if __name__=="__main__" else ()):
    x=sp.symbols('x1:%d'%(n+1),real=True); t=sp.symbols('t',positive=True); r=sp.sqrt(sum(a*a for a in x))
    # t = 1/(2(nu-1)); 1/(1-2nu) = -t/(1+t)
    al=-t/(1+t); V=[r**(2-n)*((1+t/2)*int(i==n-1)-t*(n-2)/2*x[-1]*x[i]/r**2) for i in range(n)]
    d=sum(sp.diff(V[i],x[i]) for i in range(n))
    pt=dict(zip(x,[sp.Rational(1,3),sp.Rational(-2,5),sp.Rational(3,7),sp.Rational(1,2),sp.Rational(5,4)][:n]))
    print(n,[sp.simplify((sum(sp.diff(V[i],y,2) for y in x)+al*sp.diff(d,x[i])).subs(pt)) for i in range(n)])
def forms(n,nu,eps,N=250):
    al=1/(1-2*nu); s=np.linspace(0,1,N+1); th=eps+(np.pi-eps)*s**2.5; M=2*(N+1)
    gp,gw=np.polynomial.legendre.leggauss(4); A=[np.zeros((M,M)) for _ in range(3)]
    for k in range(N):
        h=th[k+1]-th[k]
        for g,w in zip(gp,gw):
            y=th[k]+h*(g+1)/2; W=w*h/2*np.sin(y)**(n-2); c=np.cos(y)/np.sin(y)
            f=[(th[k+1]-y)/h,(y-th[k])/h]; df=[-1/h,1/h]; idx=[2*k,2*k+2,2*k+1,2*k+3]
            z=np.zeros(4); P=np.array([f[0],f[1],0,0]); dP=np.array([df[0],df[1],0,0]); Q=np.array([0,0,f[0],f[1]]); dQ=np.array([0,0,df[0],df[1]])
            # components const + lam*lin, trial (exponent lam) and test (mu=2-n-lam)
            comps=[(z,P,1),(z,Q,1),(dP-Q,z,1),(dQ+P,z,1),(P+c*Q,z,n-2),((n-1)*P+dQ+(n-2)*c*Q,P,al)]
            for C,L,wt in comps:
                T0=C+(2-n)*L
                for m,B in ((0,np.outer(T0,C)),(1,np.outer(T0,L)-np.outer(L,C)),(2,-np.outer(L,L))):
                    A[m][np.ix_(idx,idx)]+=wt*W*B
    keep=[i for i in range(M) if i not in (0,1,M-1)]
    return [a[np.ix_(keep,keep)] for a in A]
def lam0(n,nu,eps):
    A0,A1,A2=forms(n,nu,eps); m=len(A0); I=np.eye(m); Z=np.zeros((m,m))
    # (A0+lam A1+lam^2 A2)y=0 -> 1/lam eigenvalues
    S=np.linalg.solve(A0,np.hstack([A1,A2])); C=np.vstack([-S,np.hstack([I,Z])])
    e=np.linalg.eigvals(C); e=e[np.abs(e)>1e-9]; l=1/e; return l[np.argmin(abs(l))]
if __name__=="__main__":
    for n,nus in ((3,(1.05,1.2)),(4,(1.05,1.15,1.35,0.3)),(5,(1.1,1.3,1.7))):
        for nu in nus:
            g1=1-(n-3)/(4*(nu-1))
            print("n=%d nu=%.2f threshold %.2f g1=%.2f"%(n,nu,(n+1)/4,g1),["%.5f%+.0ei"%(l.real,l.imag) for l in (lam0(n,nu,e) for e in (.1,.05,.025))])
