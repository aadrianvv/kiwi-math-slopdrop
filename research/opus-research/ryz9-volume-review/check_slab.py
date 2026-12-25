# Referee's check (floating point): slab volumes from the polar formula V(theta)=int_{S^{n-1}} min(R,t/|w.xi|)^n/n dw,
# no meridian/chord machinery. (1) multiplier; (2) second-order solution: defect O(eps^3); (3) Gauss-Newton with L non-spherical.
import numpy as np
from scipy.special import roots_gegenbauer, eval_gegenbauer
Z=lambda l,lam,x: eval_gegenbauer(l,lam,x)/eval_gegenbauer(l,lam,1.0)
def slab(R,t,n,th,Na=60,Ne=60):
    # w.xi=cos(phi), w1=cos phi cos th - sin phi sin th eta; phi in (0,pi/2) doubled (R even)
    lam=(n-2)/2
    et,we=(roots_gegenbauer(Ne,lam-.5) if n>3 else (np.cos((np.arange(Ne)+.5)*np.pi/Ne),np.ones(Ne)/Ne)); we=we/we.sum()
    x,w=np.polynomial.legendre.leggauss(Na); out=[]
    for T in th:
        w1=lambda ph:np.cos(ph)*np.cos(T)-np.sin(ph)*np.sin(T)*et[:,None]
        p0=np.full((Ne,1),np.arccos(t))
        for _ in range(60): p0=np.arccos(t/R(w1(p0)))
        p1=p0*(x+1)/2; a=(t/np.cos(p1))**n*np.sin(p1)**(n-2)*p0/2
        p2=p0+(np.pi/2-p0)*(x+1)/2; b=R(w1(p2))**n*np.sin(p2)**(n-2)*(np.pi/2-p0)/2
        out.append(2*(we[:,None]*(a+b)*w).sum()/n)
    return np.array(out)
def coef(f,lam,L,x,w): # zonal coefficients
    return {l:(w*f*Z(l,lam,x)).sum()/(w*Z(l,lam,x)**2).sum() for l in L}
for n in (3,5,6):
    lam=(n-2)/2; h=np.sqrt(3/(n+4)); L0=4; s=np.sqrt(1-h*h)
    x,w=roots_gegenbauer(24,lam); th=np.arccos(x); Ls=range(0,21,2)
    F=lambda c,Lset=Ls:(lambda y:1+sum(c[l]*Z(l,lam,y) for l in c))
    e=1e-4
    print("n",n,"h^2",h*h)
    for l in (2,4,6,8,10):
        d=(slab(F({l:e}),h,n,th)-slab(F({l:-e}),h,n,th))/(2*e); m=coef(d,lam,[l],x,w)[l]
        W=Z(l-1,lam+1,h)
        print("  l",l,"multiplier",round(m,8),"ratio to s^{n-1}W_{l-1}(h)",(m/(s**(n-1)*W) if abs(W)>1e-9 else None))
    # solve K = 1+eps Z4 + sum_{l!=4} c_l Z_l against L = 1+y0+ y1 Z_10 ; unknowns y0, c_l (l=0,2,6,..20); equation all degrees
    for eps in (0.02,0.01,0.005):
        un=[l for l in Ls if l!=L0]; v=np.zeros(len(un)+1)
        def res(v):
            c=dict(zip(un,v[:-1])); c[L0]=eps
            return slab(F(c),h,n,th)-slab(F({0:v[-1],10:0.3*eps}),h,n,th)
        # degree-4 row is order eps: use coefficients
        r=lambda v:np.array(list(coef(res(v),lam,Ls,x,w).values()))
        for it in range(7):
            r0=r(v); Jm=np.array([(r(v+1e-5*E)-r(v-1e-5*E))/2e-5 for E in np.eye(len(v))]).T
            v=v-np.linalg.solve(Jm,r0)
        tf=np.linspace(0.02,1.55,30); c=dict(zip(un,v[:-1]));c[L0]=eps
        d=slab(F(c),h,n,tf)-slab(F({0:v[-1],10:.3*eps}),h,n,tf)
        print("  eps",eps,"y0/eps",round(v[-1]/eps,6),"max defect fine grid",abs(d).max(),"  |c| excluding L-part max",max(abs(c[l]-(.3*eps if l==10 else v[-1] if l==0 else 0)) for l in un))
