#!/usr/bin/env python3
"""Checks for PROOF.md: Section 6 (exact arithmetic for the 3-adic argument, floating point for the multiplier)
and the constants of Section 3 (floating point)."""
from fractions import Fraction as F
import numpy as np
from numpy.polynomial import legendre as Lg
def v3(q):
    a, b, c = q.numerator, q.denominator, 0
    while a % 3 == 0: a //= 3; c += 1
    while b % 3 == 0: b //= 3; c -= 1
    return c
x = F(3, 7)
for m in range(0, 400):                         # k = 2m+2
    s, t = F(0), F(1)
    for j in range(m+1):
        s += t; t *= F(-(m-j)*(2*m+5+2*j), (2*j+3)*(j+1))*x
    if m == 1: assert s == 0; continue
    assert s != 0 and v3(s) == v3(F(m-1)) + v3(F(2*m+7)) + (1 if m % 3 == 1 else 0), m
print("exact: P_k'(sqrt(3/7)) != 0 for even k <= 800, k != 4; 3-adic valuations as in Prop. 6.2")
c = [F(1, 7)]
c2, c3, c4 = x**2/30, -x**3/630, x**4/22680
r = lambda q: q.numerator*pow(q.denominator, -1, 9) % 9
T = 7
print("mod 9: 1/7, c2, c3, c4 =", r(F(1, 7)), r(c2), r(c3), r(c4), " B =", (-r(F(1, 7))+T*(r(c2)+(T-18)*r(c3)+(T-18)*(T-33)*r(c4))) % 9)

# multiplier: slab volume of rho = 1 + s P_k(cos) in R^3 at a direction xi, compared with 4 pi int_0^t P_k
gx, gw = Lg.leggauss(400); 
def slab(k, s, t, th):
    # polar coordinates about xi; u = z xi + sqrt(1-z^2)(cos w e + sin w f), axis = cos th xi + sin th e
    w = 2*np.pi*(np.arange(400)+.5)/400; tot = 0.0
    P = Lg.Legendre.basis(k)
    for A, B in ((0, t-5*s), (t-5*s, t+5*s), (t+5*s, 1)):
        z = (A+B)/2+(B-A)/2*gx
        cosang = z[:, None]*np.cos(th)+np.sqrt(1-z[:, None]**2)*np.cos(w)*np.sin(th)
        rad = np.minimum(1+s*P(cosang), t/z[:, None]); tot += 2*((B-A)/2*gw[:, None]*rad**3/3).sum()*2*np.pi/400
    return tot
for t in (0.3, np.sqrt(3/7)):
    for k in (2, 4, 6):
        th, s = 0.4, 1e-4
        num = (slab(k, s, t, th)-slab(k, -s, t, th))/(2*s)/Lg.Legendre.basis(k)(np.cos(th))
        ex = 4*np.pi*Lg.Legendre.basis(k).integ(lbnd=0)(t)
        print("t=%.4f k=%d numerical %.7f formula %.7f" % (t, k, num, ex))

# constants of Section 3 at eps = 1/1000
eps = 1e-3; l = np.tan(3*np.pi/8); ep = -16*eps/(1+16*eps); lam = 1+2*ep; m = (1+l*l)*ep
bp = np.arctan2(l, 1+m); bm = np.arctan2(l*lam, lam-m); P = np.hypot(l, 1+m); hp = 2/(1+l*l)
w = (1-np.cos(bm))/(lam*(1-np.cos(bp)))
print("beta+ = %.3f deg, beta- = %.3f deg, lambda = %.6f, w = %.6f, lambda^2 = %.6f, kappa = %.4f" % (np.degrees(bp), np.degrees(bm), lam, w, lam**2, np.log(w)/np.log(lam)))
print("identity P h' = lambda c+ + c- : %.2e ; sin beta- = lambda sin beta+ : %.2e" % (P*hp-lam*np.cos(bp)-np.cos(bm), np.sin(bm)-lam*np.sin(bp)))
print("convexity of K0: min(u+u'') >= %.4f" % (np.cos(3*np.pi/8+eps)*(1-(16*eps)**2)-np.sin(3*np.pi/8+eps)*256*eps))
