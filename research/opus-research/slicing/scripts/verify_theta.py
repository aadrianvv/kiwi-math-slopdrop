#!/usr/bin/env python3
"""Rigorous (Arb ball arithmetic) proof of the inequality (13) of PROOF.md:

   Lam * X2  >  2 (al*e1 + e2)      for all  0<=delta<=1/2, 1/32<=y<=oo, al>=0.

All box corners are exact rationals; every comparison is made between Arb balls,
so a printed "VERIFIED" does not depend on floating point rounding.
Usage: python verify_theta.py            (needs python-flint)
"""
import sys, time
from fractions import Fraction as Fr
from functools import lru_cache
from flint import arb, ctx, fmpq
ctx.prec = 160
INF = None                                  # stands for y = +oo
def A(q): return arb(fmpq(q.numerator, q.denominator))
def lo(a): return a.lower()                 # exact (radius 0) lower / upper end points
def hi(a): return a.upper()

@lru_cache(maxsize=None)
def E(y): return arb(0) if y is INF else (-A(y)).exp()
@lru_cache(maxsize=None)
def J(j, p, y):
    """int_0^y u^j exp(-p u) du, j=0..3, p>0 rational"""
    P = A(p); f = [1, 1, 2, 6][j]
    if y is INF: return f / P**(j+1)
    z = P*A(y); s = arb(0); t = arb(1)
    for i in range(j+1):
        s += t; t = t*z/(i+1)
    return f*(1-(-z).exp()*s)/P**(j+1)
@lru_cache(maxsize=None)
def corner(dl, y):
    """c(y) times (m1, m2, e1, e2, d, G, L) at (delta,y)"""
    if dl == 0:
        a, b, c3 = J(1, Fr(1), y), J(2, Fr(1), y), J(3, Fr(1), y)
        return (a, b, b/2, c3/2, 2*a, 2*b, 2*a)
    D = A(dl); p0, p1, p2 = Fr(1), 1+dl, 1+2*dl
    a0, b0, c0, b1, c1 = J(0,p0,y), J(0,p1,y), J(0,p2,y), J(1,p1,y), J(1,p2,y)
    return ((a0-b0)/D, (a0-2*b0+c0)/D**2, (a0-b0-D*b1)/D**2,
            (a0-2*b0+c0-D*b1+D*c1)/D**3, (a0-c0)/D, (a0-c0-2*D*c1)/D**2, 2*c1)
def cc(y): return 1-E(y)

AMAX = Fr(64); stats = dict(ybox=0, abox=0)

def box(d1, d2, y1, y2):
    """enclosures over [d1,d2]x[y1,y2]; the first six E0-averages increase in y and decrease in delta"""
    H = corner(d1, y2); K = corner(d2, y1); cH = cc(y2); cK = cc(y1)
    up = [hi(H[i]/cH) for i in range(6)]; dn = [lo(K[i]/cK) for i in range(6)]
    m1, m2, G_lo, d_lo = dn[0], dn[1], dn[5], dn[4]
    e1, e2, d_hi = up[2], up[3], up[4]
    L_lo = lo(K[6]/cH)                     # numerator increases in y, decreases in delta
    L_lo = max(L_lo, lo(d_lo - A(d2)*up[5]), key=lambda q: float(q.mid()))
    L_hi = min(hi(H[6]/cK), hi(d_hi - A(d1)*G_lo), key=lambda q: float(q.mid()))
    return dict(c1=lo(cK), c2=hi(cH), m1=m1, m2=m2, e1=e1, e2=e2, d_lo=d_lo, d_hi=d_hi,
                G=G_lo, L_lo=L_lo, L_hi=L_hi, D1=A(d1), D2=A(d2))

def lam_lower(b, t1, t2):
    """lower bound of Lam for t in [t1,t2]
       Lam = G + t d (d/2-L) + t^2 delta d^2 (d k(z) - L/(1-z)) + L/(1-z),  z=t delta d,  k(z)>=1/3+z/4"""
    z1 = lo(t1*b['D1']*b['d_lo']); z2 = hi(t2*b['D2']*b['d_hi'])
    if not (z2 < 1): return None
    q = b['d_lo']/2 - b['L_hi']                       # d/2-L >= q
    s = lo(q)
    T1 = (t1*b['d_lo']*s) if s >= 0 else (t2*b['d_hi']*s)
    w = hi(t2*t2*b['D2']*b['d_hi']**2)                # t^2 delta d^2 <= w
    T2 = lo(t1*t1*b['D1']*b['d_lo']**3*(arb(1)/3+z1/4))
    f = lo(1-w)
    if not (f > 0): return None
    T3 = b['L_lo']*f/(1-z1)
    return lo(b['G'] + T1 + T2 + T3)

def al_ok(b, a1, a2, depth):
    stats['abox'] += 1
    A1 = A(a1); c1, c2 = b['c1'], b['c2']
    if a2 is None:                                   # al >= a1
        l = lam_lower(b, arb(0), hi(c2/(c2+A1)))
        if l is None or not (l > 0): return False
        # l*al^2/3 - 2 e1 al - 2 e2 : positive at a1 and derivative positive from a1 on
        return bool(lo(l*A1*A1/3-2*b['e1']*A1-2*b['e2']) > 0) and bool(lo(2*l*A1/3-2*b['e1']) > 0)
    A2 = A(a2)
    l = lam_lower(b, lo(c1/(c1+A2)), hi(c2/(c2+A1)))
    if l is not None and l > 0:
        X2 = (A1**3/3 + c1*(A1*A1+2*A1*b['m1']+b['m2']))/(c1+A2)
        if lo(l*X2 - 2*(A2*b['e1']+b['e2'])) > 0: return True
    if depth == 0: return False
    mid = (a1+a2)/2
    return al_ok(b, a1, mid, depth-1) and al_ok(b, mid, a2, depth-1)

def solve(d1, d2, y1, y2, level):
    stats['ybox'] += 1
    b = box(d1, d2, y1, y2)
    if al_ok(b, AMAX, None, 0) and al_ok(b, Fr(0), AMAX, 16): return True
    if level == 0:
        print("FAILED at", d1, d2, y1, y2); return False
    dm = (d1+d2)/2
    if y2 is INF: parts = [(y1, 2*y1), (2*y1, INF)]
    else:
        ym = (y1+y2)/2; parts = [(y1, ym), (ym, y2)]
    # split the relatively longer side
    if y2 is INF and y1 >= 12 or (y2 is not INF and (y2-y1)/y1 < 2*(d2-d1)):
        return solve(d1, dm, y1, y2, level-1) and solve(dm, d2, y1, y2, level-1)
    return all(solve(d1, d2, p, q, level-1) for p, q in parts)

if __name__ == "__main__":
    t0 = time.time(); ok = True
    ys = [Fr(1, 32)*2**i for i in range(10)] + [INF]      # 1/32 ... 16, oo
    for i in range(8):
        for y1, y2 in zip(ys, ys[1:]):
            r = solve(Fr(i, 16), Fr(i+1, 16), y1, y2, 24)
            ok &= r
            if not r: break
        print("delta in [%d/16,%d/16]:" % (i, i+1), "ok" if ok else "FAILED", stats, "%.0fs" % (time.time()-t0), flush=True)
        if not ok: break
    print("VERIFIED" if ok else "NOT VERIFIED")
    sys.exit(0 if ok else 1)
