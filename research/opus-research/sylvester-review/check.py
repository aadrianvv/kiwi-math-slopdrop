"""Independent recheck of the [V] inequalities of sylvester/PROOF.md (written without reusing
verify.py).  Part A is rigorous (exact Sturm counts / flint balls).  Part B is floating point.
Run: python check.py"""
import math, sympy as sp, numpy as np
from flint import arb, ctx
ctx.prec=160
Q=sp.Rational; ab=lambda q: arb(int(sp.Rational(q).p))/arb(int(sp.Rational(q).q)); pi=arb.pi()
def ok(name,c,extra=""):
    assert c, name
    print("ok  ",name,extra)
print("--- A. rigorous")
f1=1/arb(12).sqrt(); f2=1/(6*arb(3).sqrt()); f3=arb(6)/(16*arb(125).sqrt())
SD=arb(13)/720-pi**2/15015; ratio=(arb(9)/715)*(4*pi/3)*arb(125).sqrt()   # S(B)/L_B^3
c3=SD/f3/ratio; cc=arb(8799)/10000
ok("c_3 > .8799, 1/c_3 < 1.1365", c3>cc and 1/c3<arb(11365)/10000, c3.str(8))
ok("Thm 4: f1 f2/f3 < .8799", f1*f2/f3<cc, (f1*f2/f3).str(8)); ok("(b) even", 1/(12*f2)<cc, (1/(12*f2)).str(8))
# (b) odd: exact form of sector inequality, n=5..399; analytic tail recomputed
for n in range(5,400,2):
    p,l=(pi/n).cos(),(pi/n).sin()
    assert ((2+p)/3)**2 < 8*cc*f2*n*l*p*(3+2*p-2*p*p)/6
x=sp.symbols('x')                                    # x = phi^2 in (0,.1219]
e=x/2-x**2/24                                        # lower bound for 1-cos; 1-e>=cos(pi/9)>.939
low=(1-2*x/3)*(1+2*e*Q(939,1000)/3)-(1-Q(3821,10000)*x)
ok("(b) n>=9 series step", (pi/9)**2<ab(Q(1219,10000)) and (pi/9).cos()>ab(Q(939,1000)) and
   sp.count_roots(sp.Poly(sp.cancel(low/x),x),0,Q(1219,10000))==0 and low.subs(x,Q(1,10))>0)
ok("(b) n>=9 final", 4*pi*cc*f2*(1-ab(Q(3821,10000))*(pi/9)**2)>1)
# (a) quintic: Sturm count, sqrt(3)>1.732
R=sp.symbols('R'); a0,b0,c0=Q(1557,1000),Q(1689,10000),Q(172,100)
P=sp.Poly(b0*R**5-R**4+a0*R**3-c0,R)
ok("(a) quintic has no root in [1.732,oo) and is >0 there", sp.count_roots(P,Q(1732,1000),sp.oo)==0 and P.eval(3)>0,
   "real roots "+str([round(float(r),4) for r in sp.Poly(P).nroots() if abs(sp.im(r))<1e-12]))
ER=ab(a0+5*b0)-ab(c0)*(4*pi/3)*cc*f3; r=3*ER/8
ok("(a) bound", 1/(2*(1-r*r).sqrt())<cc, (1/(2*(1-r*r).sqrt())).str(8))
# (c): 1.02 alpha + kappa <= 2.024 as exact polynomial inequality on [0,1]
t,u=sp.symbols('t u'); I=lambda g,lo,hi: sp.integrate(sp.expand(g),(u,lo,hi))
rho=u; L=1-t
Ev =sp.factor(I(2*rho,0,t)+sp.cancel(I(2*rho*(1-rho),t,1)/L))
Ev3=sp.expand(I(2*rho,0,t)+sp.cancel(I(2*rho*(1-rho)**3,t,1)/L**3))
Ew =sp.expand(I(4*rho**3,0,t)+sp.cancel(I(4*rho**3*(1-rho),t,1)/L))
assert sp.expand(Ev-(1+t+t*t)/3)==0 and sp.expand(Ev3-(t*t+2*(L/4-L*L/5)))==0
assert sp.expand(Ew-(t**4+4*(L/2-L*L+Q(3,4)*L**3-L**4/5)))==0
base=sp.Poly(Q(2024,1000)*Ev-Ew,t); G=sp.Poly(sp.expand(base.as_expr()**3-Q(102,100)**3*Ev3),t)
ok("(c) 1.02 alpha + kappa < 2.024 on [0,1] (Sturm)", sp.count_roots(base,0,1)==0 and base.eval(0)>0 and
   sp.count_roots(G,0,1)==0 and G.eval(0)>0)
J=(Q(6,10)*Q(2024,1000)/Q(102,100))**3*(Q(4,10)*Q(2024,1000))**2
ok("(c) 3J<1.1062, L^3<.8711 f3", J<Q(11062,10000) and f1*f2*ab(J).sqrt()/f3<ab(Q(8711,10000)), "%.7f"%J)
# Theorem 5 / 6
ok("Thm 5 constants", (arb(15)/2).log()*ab(Q(13,2))-arb(13).gamma().log()/2<ab(Q(311,100)) and
   ab(Q(9,2))*arb(2).log()>ab(Q(311,100)))
def kap(m): return (1+1/arb(m))**(arb(m)/2)*(arb(13).lgamma()/2+arb(m+1).lgamma()/2-arb(m+13).lgamma()/2).exp()/arb(m+1).sqrt()
def qk(k): return pi.sqrt()*arb(k+1)**(arb(k+1)/2)/((4*pi)**(arb(k)/2)*(arb(k+1)/2).gamma())
def qs(k): return (arb(1).exp()/2).sqrt()*arb(k+1).sqrt()*(arb(1).exp()/(2*pi))**(arb(k)/2)
ok("Thm 6: q_k<=stated bound<kappa_m, d=41..1500", all(qk(d-1)<qs(d-1)<kap(d+1) for d in range(41,1501)))
print("     with exact q_k first good d =", next(d for d in range(3,60) if qk(d-1)<kap(d+1)),"; stated bound first good d =",next(d for d in range(3,60) if qs(d-1)<kap(d+1)))
print("--- B. floating point")
rng=np.random.default_rng(7)
# concavity of Phi in s=R^2
for d in (1,2,3,5,9):
    p=(np.arange(4000)+.5)/2000-1; w=(1-p*p)**((d-1)*(d+2)/2); g=(1-p*p)**((d-1)/2)
    s=np.linspace(.05,9,60); F=[ (w[:,None]*g[None,::8]*abs(p[:,None]-math.sqrt(q)*p[None,::8])).sum() for q in s]
    print(f"d={d}: max second difference of Phi {np.diff(F,2).max()/F[0]:.2e} (should be <=0 up to rounding)")
# planar bodies with rotation of order n: L^2/f_2
def L2(P):
    x,y=P[:,0],P[:,1]; X,Y=np.roll(x,-1),np.roll(y,-1); c=x*Y-X*y; A=c.sum()/2
    return ((c*(x*x+x*X+X*X+y*y+y*Y+Y*Y)).sum()/12)/2/A/A
from scipy.spatial import ConvexHull
for n in (4,5,7,9):
    best=0
    for _ in range(4000):
        k=rng.integers(1,4); th=rng.random(k)*2*math.pi/n; rr=1-rng.random(k)*(1-math.cos(math.pi/n)); a=(th[:,None]+2*math.pi*np.arange(n)/n).ravel(); q=np.repeat(rr,n)
        V=np.c_[q*np.cos(a),q*np.sin(a)]; V=V[ConvexHull(V).vertices]; best=max(best,L2(V)*6*math.sqrt(3))
    print(f"order {n}: max L^2/f_2 over random polygons {best:.5f} (needed <= .8799)")
# halving identity and the bounds of case (a), cube and octahedron and cylinder
N=1500000
def run(name,x,Lk):       # Lk = exact L_K^3
    S=np.cov(x.T); x=x@np.linalg.inv(np.linalg.cholesky(S)).T; V=1/Lk
    th=rng.standard_normal((400,3)); th/=np.linalg.norm(th,axis=1)[:,None]
    h=[abs(x[::20]@q).mean() for q in th]; r=min(h); q=th[int(np.argmin(h))]
    m=np.linalg.norm(x,axis=1).mean(); xp=x[x@q>0]
    LL=math.sqrt(np.linalg.det(np.cov(xp.T)))/(V/2)*16*125**.5/6
    print(f"{name:10s} min h={r:.4f} <= E|X|/2={m/2:.4f}; L_K+^3/f3={LL:.4f} vs 2 sqrt(1-r^2) L_K^3/f3={2*math.sqrt(1-r*r)*Lk*16*125**.5/6:.4f} (<=1)")
run("cube",rng.random((N,3))-.5,12**-1.5)
e=rng.exponential(size=(N,4)); e=(e/e.sum(1)[:,None])[:,:3]*rng.choice([-1,1],(N,3)); run("octahedron",e,(1/10)**1.5/(4/3))
z=rng.standard_normal((N,3)); z/=np.linalg.norm(z,axis=1)[:,None]; z*=rng.random(N)[:,None]**(1/3); run("ball",z,.2**1.5/(4*math.pi/3))
# Lemma 3 variance bound on random projections
mx=0
for _ in range(3000):
    m=rng.integers(2,12); k=rng.integers(1,m+1); B=np.linalg.qr(rng.standard_normal((m,k))+rng.choice([0,3])*np.ones((m,1)))[0]; Pm=B@B.T
    v=Pm.sum(1); s=v@v; D=np.diag(Pm); mx=max(mx,(4*s+2*k+6*D@D+8*D@v)/(12*(k+s)))
print("max Var Q/(12 q) over random projections %.4f (<=1)"%mx)
print("ALL CHECKS PASSED")
