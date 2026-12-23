#!/usr/bin/env python3
"""Referee checks. (A) Prop 3: exact zeros of P_k'(s) at s^2=3/7 via the Legendre recurrence (integers), k<=1500; residues of B mod 9.
(B) multiplier: derivative of vol(K_rho n S_t) at the ball by mpmath 2D quadrature on the exact radial integral.
(C) Section 3 constants, exact in Q(sqrt2) numerically at 40 digits. (D) Theorem 2: identity (5.1) and area invariance on an ellipse pair."""
import mpmath as mp, numpy as np
from fractions import Fraction as Fr
mp.mp.dps=40
# (A) P_k(s) for s^2=3/7: P_k = A_k (even k) or s*A_k (odd k), A_k rational. (1-s^2)P_k' = k(P_{k-1}-sP_k) -> for even k: = s*k*(A_{k-1}-A_k)
x=Fr(3,7); A=[Fr(1),Fr(1)]
# recurrence: (k+1)P_{k+1}=(2k+1)sP_k-kP_{k-1}; k even -> P_{k+1}=s*A_{k+1}: A_{k+1}=((2k+1)A_k-kA_{k-1})/(k+1); k odd -> x*A_k
A=[Fr(1),Fr(1)]
for k in range(1,1500): A.append((Fr(2*k+1)*(A[k] if k%2==0 else x*A[k])-k*A[k-1])/(k+1))
zeros=[k for k in range(2,1501,2) if A[k-1]==A[k]]
print("(A) even 2<=k<=1500 with P_k'(sqrt(3/7))=0:",zeros)
# (B)
mp.mp.dps=24; t=mp.sqrt(mp.mpf(3)/7)
for tt in (mp.mpf('0.3'),t):
    for k in (2,4,6):
        th=mp.mpf('0.7')
        # first variation = int_{|z|<t} int_0^{2pi} P_k(z cos th+sqrt(1-z^2) sin th cos w) dw dz
        val=mp.quad(lambda z: mp.quad(lambda w: mp.legendre(k,z*mp.cos(th)+mp.sqrt(1-z*z)*mp.sin(th)*mp.cos(w)),[0,mp.pi/2,mp.pi]),[-tt,0,tt])*2
        ex=4*mp.pi*mp.quad(lambda z:mp.legendre(k,z),[0,tt])*mp.legendre(k,mp.cos(th))
        ex2=-4*mp.pi*(1-tt**2)*mp.diff(lambda z:mp.legendre(k,z),tt)/(k*(k+1))*mp.legendre(k,mp.cos(th))
        assert abs(val-ex)<1e-20 and abs(ex-ex2)<1e-15
        # finite difference of the actual volume, integrand split exactly at the kink rho=t/|z|
        if k<6:
            def vol(s):
                def f(w):
                    r=lambda z:1+s*mp.legendre(k,z*mp.cos(th)+mp.sqrt(1-z*z)*mp.sin(th)*mp.cos(w))
                    zk=mp.findroot(lambda z:z*r(z)-tt,tt); zk2=mp.findroot(lambda z:z*r(z)+tt,-tt)
                    return mp.quad(lambda z:r(z)**3/3,[zk2,0,zk])+tt**3/3*((1/zk**2-1)/2+(1/zk2**2-1)/2)
                n=24; return sum(f(2*mp.pi*(i+mp.mpf(1)/2)/n) for i in range(n))*2*mp.pi/n
            mp.mp.dps=16; h=mp.mpf('1e-4'); fd=(vol(h)-vol(-h))/(2*h); mp.mp.dps=24
            print("(B) t=%s k=%d finite difference %s  formula %s"%(mp.nstr(tt,5),k,mp.nstr(fd,10),mp.nstr(ex,10)))
# (C)
mp.mp.dps=40; eps=mp.mpf(1)/1000; l=1+mp.sqrt(2); q=-32*eps/(1+16*eps); lam=1+q; m=(1+l*l)*q/2; P=mp.hypot(l,1+m); Pm=mp.hypot(l,1-m/lam); h=2/(1+l*l)
cp=(1+m)/P; cm=(1-m/lam)/Pm; W=(1-cm)/(1-cp); w=W/lam
print("(C) lam=%s m=%s b+=%s b-=%s w=%s lam^2=%s kappa=%s"%tuple(mp.nstr(v,9) for v in (lam,m,mp.degrees(mp.acos(cp)),mp.degrees(mp.acos(cm)),w,lam**2,mp.log(w)/mp.log(lam))), " residuals",mp.nstr(Pm-P/lam,3),mp.nstr(P*h-lam*cp-cm,3))
# (D) areas: ellipse K; orbit identity g(S(x))=g(x)+G(S x), with G from areas by finite differences of an exactly computed cap area
a,b=mp.mpf(2),mp.mpf('1.5')
def ell(phi):
    n=(mp.cos(phi),mp.sin(phi)); v=(-n[1],n[0]); qa=(v[0]/a)**2+(v[1]/b)**2; qb=(n[0]*v[0]/a**2+n[1]*v[1]/b**2); qc=(n[0]/a)**2+(n[1]/b)**2-1
    r=mp.sqrt(qb*qb-qa*qc); return (-qb+r)/qa,(qb+r)/qa
def cap(phi): H=mp.hypot(a*mp.cos(phi),b*mp.sin(phi)); s=1/H; return a*b*(mp.acos(s)-s*mp.sqrt(1-s*s))
wr=0; wr2=0
for i in range(12):
    y=mp.mpf(i)/4+mp.mpf('.1'); lp,lm=ell(y); wr=max(wr,abs(mp.diff(cap,y)-(lp**2-lm**2)/2)); z=y+2*mp.atan(lp); wr2=max(wr2,abs(ell(z)[1]-lp))
print("(D) max|C'-(l+^2-l-^2)/2| = %s ; max|l-(S x)-l+(x)| = %s"%(mp.nstr(wr,3),mp.nstr(wr2,3)))
