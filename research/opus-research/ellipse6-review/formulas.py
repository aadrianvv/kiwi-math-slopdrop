#!/usr/bin/env python3
"""Symbolic check of the formulas in verify.cpp and exactcheck.py, and the worst-case
integer sizes in verify.cpp.  Needs sympy.  The formulas are retyped from the source."""
import itertools
from math import comb
import sympy as sp
t, w, th = sp.symbols('t w theta', real=True)
c = sp.symbols('c0:5', real=True)
def f(C, S): return c[0]+c[1]*C+c[2]*S+c[3]*(C*C-S*S)+c[4]*2*S*C
zero = lambda e: sp.simplify(sp.expand(e)) == 0
for s in (1, -1):
    C, S = s*(1-t*t)/(1+t*t), 2*s*t/(1+t*t)
    assert zero(C*C+S*S-1)
    true = sp.expand(sp.cancel(f(C, S)*(1+t*t)**2))
    a, b = s*c[1], s*c[2]
    p = [c[0]+a+c[3], 2*b+4*c[4], 2*c[0]-6*c[3], 2*b-4*c[4], c[0]-a+c[3]]
    assert zero(true-sum(p[k]*t**k for k in range(5)))
    q = [sum(p[k]*comb(k, j)*2**j*(-1)**((k-j) % 2) for k in range(j, 5)) for j in range(5)]
    inv = [12, 3, 2, 3, 12]
    B = [sp.expand(sum(comb(i, j)*inv[j]*q[j] for j in range(i+1))) for i in range(5)]
    bern = sum(B[i]*comb(4, i)*w**i*(1-w)**(4-i) for i in range(5))
    assert zero(bern-12*true.subs(t, 2*w-1))
    # value(): f at t=a/64 times (64^2+a^2)^2
    A = sp.symbols('A', real=True)
    d, x, y = 4096+A*A, s*(4096-A*A), s*128*A
    val = c[0]*d*d+c[1]*x*d+c[2]*y*d+c[3]*(x*x-y*y)+2*c[4]*x*y
    assert zero(val-sp.expand(true.subs(t, A/64)*4096**2))
    D = 2*32767
    norm = max(sum(abs(e.coeff(v)) for v in c) for e in B)
    print('s=%+d parametrisation, Bernstein and value() formulas correct; max |b| <= %d (2^%.1f)' % (s, norm*D, sp.log(norm*D, 2).evalf()))
# de Casteljau loop of verify.cpp, both halves scaled by 16
b = sp.symbols('b0:5'); a = list(b); L = [0]*5; R = [0]*5
for k in range(5):
    L[k] = a[0]*2**(4-k); R[4-k] = a[4-k]*2**(4-k)
    for j in range(4-k): a[j] += a[j+1]
P = lambda z, u: sum(z[i]*comb(4, i)*u**i*(1-u)**(4-i) for i in range(5))
assert zero(P(L, w)-16*P(b, w/2)) and zero(P(R, w)-16*P(b, (1+w)/2))
g = max(sum(abs(sp.expand(e).coeff(v)) for v in b) for e in L+R)
print('de Casteljau step correct; growth factor per halving', g, '; after 14 halvings |b| <= 2^%.1f' % sp.log(norm*D*g**14, 2).evalf())
