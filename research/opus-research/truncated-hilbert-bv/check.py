#!/usr/bin/env python3
"""Numerical sanity check of the step functions in PROOF.md (100-digit arithmetic; not part of the proof).

f = h*1_[0,t) - q,  h = sqrt(m+1), t = 1/(m+1),  q(x) = h * int_0^t psi(x-s) ds,  psi = -nu((-inf,x]),
nu = sum_k (-1)^k/(4 n sin^2(th_k/2)) delta_{-sin th_k},  th_k = (2k-1)pi/(2n), k=1..2n, n=m+1   (M. Riesz).
f' = h(delta_0 - delta_t) + h * [density nu((x-t,x])], so f is piecewise linear and everything is explicit.
"""
from mpmath import mp, mpf, pi, sin, sqrt, log, quad
mp.dps = 100
def nu(n):
    d = {}
    for k in range(1, 2*n+1):
        th = (2*k-1)*pi/(2*n)
        d.setdefault(k, (-sin(th), (-1)**k/(4*n*sin(th/2)**2)))
    return sorted(d.values())
print(" m   max|moment|<=m   nu mass-n    TV(f)/sqrt(m+1)  ||f||_2   kappa/sqrt(m+1)  ||Hf||_L2(4,5)/||f||  *2^m")
for m in (1, 2, 4, 8, 12, 16, 24):
    n = m+1; h = sqrt(mpf(n)); t = 1/mpf(n); N = nu(n)
    mass = sum(abs(w) for _, w in N)
    assert abs(sum(w for _, w in N)) < mpf(10)**-80
    # moments of f: int f x^k = h t^{k+1}/(k+1) - h int_0^t int psi(x)(x+s)^k dx ds, and
    # int psi(x) (x+s)^k dx = int (x+s)^{k+1}/(k+1) dnu ; integrate in s exactly
    def mom(k):
        q = h*sum(w*((x+t)**(k+2)-x**(k+2)) for x, w in N)/((k+1)*(k+2))
        return h*t**(k+1)/(k+1) - q
    worst = max(abs(mom(k)) for k in range(m+1))
    # piecewise linear q: q(x) = -h * int_{x-t}^{x} nu((-inf,u]) du = -h*sum w*(clip(x-xi,0,t))
    def q(x): return -h*sum(w*min(max(x-xi, 0), t) for xi, w in N)
    def f(x): return (h if 0 <= x < t else mpf(0)) - q(x)
    br = sorted(set([mpf(0), t] + [x for x, _ in N] + [x+t for x, _ in N]))
    qv = [q(x) for x in br]
    TV = 0; L2 = 0
    for i in range(len(br)-1):
        a, b = br[i], br[i+1]
        c = h if (a >= 0 and b <= t) else mpf(0)
        u, v = c-qv[i], c-qv[i+1]
        TV += abs(u-v); L2 += (b-a)*(u*u+u*v+v*v)/3
    TV += 2*h
    # Hf(y) = (1/pi) int f(x)/(y-x) dx, y in (4,5): by parts from f'
    def Hf(y):
        L = lambda x: -log(y-x)              # derivative in x is 1/(y-x)
        G = lambda x: (y-x)*log(y-x)-(y-x)   # derivative in x is -log(y-x)
        s = h*(L(t)-L(mpf(0)))
        for xi, w in N:                      # - int q/(y-x) = int q' L  with q' = -h*w on (xi,xi+t)
            s += -h*w*(G(xi+t)-G(xi))
        return s/pi
    nH = sqrt(quad(lambda y: Hf(y)**2, [4, 4.25, 4.5, 5]))
    L2 = sqrt(L2); r = nH/L2
    print("%2d   %s   %s   %s   %s   %s   %s   %s" % (m, mp.nstr(worst,3), mp.nstr(mass-n,3), mp.nstr(TV/h,6),
          mp.nstr(L2,6), mp.nstr(TV/L2/h,6), mp.nstr(r,4), mp.nstr(r*mpf(2)**m,4)))
    assert worst < mpf(10)**-70 and TV <= 3*h*(1+mpf(10)**-60) and L2 >= 0.5 and r <= mpf(2)**-m
print("all assertions passed")
