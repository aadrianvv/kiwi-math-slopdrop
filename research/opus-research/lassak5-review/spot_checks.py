#!/usr/bin/env python3
"""Small independent spot checks (mpmath / sympy) for lassak5/PROOF.md: constants, Lemma 2, 8.3, the
combinatorial sums of 8.1(ii),(iv), and where the argument breaks in hyperbolic geometry."""
from mpmath import mp, mpf, sin,cos,tan,asin,acos,atan,sqrt,pi,sinh,tanh,asinh,atanh
import random; mp.dps=30; random.seed(1)
S=lambda p:p-mpf(4)/3*acos(sqrt(cos(p))); s0=asin(mpf(1)/3)/2
rho=sqrt(3)
for _ in range(8): rho=1/cos(mpf(3)/2*s0*rho)
print("rho limit",mp.nstr(rho,8)," k'(0)",mp.nstr(1-4/(3*sqrt(2))-3*mpf('.0598')/pi,5)," S(.2)/.2",mp.nstr(S(mpf('.2'))*5,6)," S(pi/3-.2)/.2",mp.nstr(S(pi/3-mpf('.2'))*5,6)," cos^2(pi/4+s0)",mp.nstr(cos(pi/4+s0)**2,10))
def F(p,w): s=asin(sin(w)*tan(p/2)**2)/2; return 2*atan(sqrt(tan(w/2)*tan(s)))
def Fd(p,w): # directly from the right triangle: bisection for b with tan b/tan(w-b)=cos p
    lo,hi=mpf(0),w/2
    for _ in range(110):
        b=(lo+hi)/2
        if tan(b)/tan(w-b)<cos(p): lo=b
        else: hi=b
    return acos(cos(w-b)/cos(b))
g2=[pi/3*i/40 for i in range(1,40)]; ws=[pi/2*mpf(k)/20 for k in range(1,20)]
print("F formula error",mp.nstr(max(abs(F(p,w)-Fd(p,w)) for p in g2[::6] for w in ws[::4]),3))
print("Lemma 2: max of ratio_w - ratio_pi/2 (<0):",mp.nstr(max(F(p,w)/F(pi/3,w)-acos(sqrt(cos(p)))*4/pi for p in g2 for w in ws),4))
print("Lemma 8a: min of S-lam(3phi/pi-x) (>0):",mp.nstr(min(S(p)-mpf('.0598')*(3*p/pi-3*tan(p/2)**2) for p in [pi/3*i/2000 for i in range(1,2000)]),4))
# 8.1: random small pivots in a gap, distances bounded by unrolling with x_l<=r phi_l; compare with claimed sums
bad=0
for _ in range(20000):
    m=random.randint(1,7); f=[random.random()**3 for _ in range(m)]; t=random.random()*3.2/sum(f); f=[t*q for q in f]
    r=random.random(); xi=random.random(); mu=sum(f); th=r*mu*(1+mu/2); tot=0; dd=0
    X=[r*q for q in f]
    for k in range(m):
        D=xi+X[k]+2*sum(X[:k])+sum(f[l]*(X[k]+X[l]+2*sum(X[l+1:k])) for l in range(k)); tot+=f[k]*D*D
        for k2 in range(k+1,m):
            D=X[k]+X[k2]+2*sum(X[k+1:k2])+sum(f[l]*(X[l]+X[k2]+2*sum(X[l+1:k2])) for l in range(k+1,k2)); dd=max(dd,D-2*th)
    if tot>mu*(xi*xi+2*xi*th+4*th*th/3)*(1+1e-12) or dd>1e-12: bad+=1
print("8.1(ii),(iv) violations:",bad)
# hyperbolic analogue: sinh2s = sinh w tan^2(phi/2), tanh^2(F/2)=tanh(w/2)tanh s
def Fh(p,w): s=asinh(sinh(w)*tan(p/2)**2)/2; return 2*atanh(sqrt(tanh(w/2)*tanh(s)))
for w in (.5,1,2,4,8):
    w=mpf(w); print("hyperbolic w",w," 5-gon-type sum 5F(pi/5)/3F(pi/3) =",mp.nstr(5*Fh(pi/5,w)/(3*Fh(pi/3,w)),6)," F'' at pi/6:",mp.nstr(mp.diff(lambda p:Fh(p,w),pi/6,2),4))
