#!/usr/bin/env python3
"""Rigorous (ball arithmetic, python-flint) verification of the one- and two-variable
inequalities (V1)-(V5) used in PROOF.md.  Run:  python3 verify_d3.py
Every comparison is made between arb balls, so "True" means proved up to the
correctness of the arb library."""
from flint import arb, arb_series, ctx
ctx.prec = 100
PI = arb.pi()
A3 = PI / 3
SQ3 = arb(3).sqrt()

def hull(a, b):
    a, b = arb(a), arb(b)
    return arb((a + b) / 2, abs(b - a) / 2 + arb(10) ** -25)

# ---------- functions of delta = pi/3 - beta, valid for arb and arb_series ----------
def basic(d):
    be = A3 - d
    s, C = be.sin(), be.cos()
    N = d + s * C
    k = 2 * d / N
    q = 1 - k * s * s / 3
    return be, s, C, N, k, q

def series(x, n):
    """x + t as a power series mod t^n"""
    return arb_series([x, 1], n)

def coeffs(f, x, n):
    ctx.cap = n
    r = f(series(x, n))
    return [r[i] for i in range(n)]

def params(d):
    """kappa, c, lambda, b0 along the regular family"""
    be, s, C, N, k, q = basic(d)
    K = k * (1 + C * C / 2)
    w = (2 + C * C).sqrt()
    c = SQ3 * q * s / w
    return K, c, 1 - K / 3 - c, C / w

def rat_sub(lo, hi, n):
    lo, hi = arb(lo), arb(hi)
    pts = [lo + (hi - lo) * i / n for i in range(n + 1)]
    return pts

# ---------- (V1) ----------
def H(d):
    """8(qC+q's) d N - q s (4-sec^2)(d cos 2b + sC);  q' = dq/dbeta"""
    be, s, C, N, k, q = basic(d)
    # k = 2/(1+sC/d):  dk/dbeta = -2 (d cos2b + sC)/N^2   (dd/dbeta=-1)
    M = d * (2 * be).cos() + s * C
    kp = -2 * M / (N * N)
    qp = -(kp * s * s + 2 * k * s * C) / 3
    return 8 * (q * C + qp * s) * d * N - q * s * (4 - 1 / (C * C)) * M

def V1():
    ok = True
    # near d=0:  H(0)=H'(0)=0 (checked by hand in PROOF.md, and here numerically), H''>0 on [0,0.1]
    c0 = coeffs(H, arb(0), 3)
    ok &= bool(abs(c0[0]) < 1e-20) and bool(abs(c0[1]) < 1e-20)
    pts = rat_sub(0, arb(1) / 10, 200)
    for a, b in zip(pts, pts[1:]):
        ok &= bool(coeffs(H, hull(a, b), 3)[2] > 0)
    # away from 0
    pts = rat_sub(arb(1) / 10, A3, 4000)
    for a, b in zip(pts, pts[1:]):
        x = hull(a, b)
        be, s, C, N, k, q = basic(x)
        if not H(x) > 0:
            ok = False
    return ok

# ---------- (V2) lambda ----------
def V2():
    """kappa strictly decreasing in beta is proved by hand.
    (a) lambda >= 0 whenever kappa <= 2, lambda>0 for d in (0,d*], kappa(d*)>2
    (b) lambda >= -0.005 kappa for all d in (0,pi/3)."""
    ok = True
    dstar = arb(71) / 100
    ok &= bool(params(dstar)[0] > 2)
    f = lambda d: params(d)[2]
    ok &= bool(abs(params(arb(0))[2]) < 1e-20)
    pts = rat_sub(0, arb(1) / 20, 100)
    for a, b in zip(pts, pts[1:]):
        ok &= bool(coeffs(f, hull(a, b), 2)[1] > 0)
    pts = rat_sub(arb(1) / 20, dstar, 4000)
    for a, b in zip(pts, pts[1:]):
        ok &= bool(f(hull(a, b)) > 0)
    pts = rat_sub(dstar, A3, 4000)
    for a, b in zip(pts, pts[1:]):
        K, c, l, b0 = params(hull(a, b))
        ok &= bool(l + arb(5) / 1000 * K > 0)
    return ok

# ---------- value of Phi at the critical regular point ----------
def Aarc(x_sin, cosh):
    return (x_sin * cosh).asin()

def Phi0(d):
    be, s, C, N, k, q = basic(d)
    K, c, l, b0 = params(d)
    return (1 - K / 3) * (A3 - Aarc(s, 1 / SQ3)) - c * (PI / 6) - (2 - K) / 3 * b0 * d

def V3():
    """for kappa >= 2:  (i) pi Gm <= 6 Phi0,  (ii) (4pi/3) Gm + (pi/3) tau <= 6 Phi0,
       (iii) (2pi/3)(Gm+tau) <= 6 Phi0, where Gm = kappa/(9 sqrt3)+lambda^+,
       tau = (3c/2-kappa/6)^+ 2/(3 sqrt3) + lambda^-"""
    ok = True
    # find d1 with kappa(d1) < 2 (kappa increasing in d)
    d1 = arb(70) / 100
    ok &= bool(params(d1)[0] < 2)
    pts = rat_sub(d1, A3, 4000)
    for a, b in zip(pts, pts[1:]):
        x = hull(a, b)
        K, c, l, b0 = params(x)
        zero = arb(0)
        Gm = K / (9 * SQ3) + l.max(zero)
        tau = (3 * c / 2 - K / 6).max(zero) * 2 / (3 * SQ3) + (-l).max(zero)
        P = 6 * Phi0(x)
        ok &= bool(PI * Gm < P) and bool(4 * A3 * Gm + A3 * tau < P) and bool(2 * A3 * (Gm + tau) < P)
        # used when lambda<0 and b<=0.3 (V3'):  2 pi kappa*0.3*0.91/6 < 6 Phi0
        ok &= bool(2 * PI * K * arb(273) / 1000 / 6 < P)
    return ok

def V5():
    """6 Phi0 > 2 pi max(lambda,0) for all d in (0,pi/3)"""
    ok = True
    f = lambda d: 6 * Phi0(d) - 2 * PI * params(d)[2]
    ok &= bool(abs(f(arb(0))) < 1e-20)
    pts = rat_sub(0, arb(1) / 20, 200)
    for a, b in zip(pts, pts[1:]):
        ok &= bool(coeffs(f, hull(a, b), 2)[1] > 0)
    pts = rat_sub(arb(1) / 20, A3, 4000)
    for a, b in zip(pts, pts[1:]):
        x = hull(a, b)
        ok &= bool(f(x) > 0) and bool(Phi0(x) > 0)
    return ok

# ---------- (V4): the case 0 not in the interior of P ----------
def crit_lambda0(K):
    """enclosure of the unique root beta of  c^2 = (1-K/3)^2 (lambda=0), 0<K<=2, and of
       mu(K) = 6 Phi / K there."""
    K = arb(K)
    def F(d):
        be, s, C, N, k, q = basic(d)
        t2 = (s / C) ** 2
        return q * q / 3 * (t2 + (4 * s * s - t2) * k / K) - (1 - K / 3) ** 2
    # in the admissible range k(beta)<K ; k increasing in d.  lower end d=0: F>0; upper end k=K
    lo, hi = arb(0), A3 * (1 - arb(2) ** -40)
    for _ in range(70):                      # d with k(d)=K
        m = ((lo + hi) / 2).mid()
        if basic(m)[4] < K: lo = m
        else: hi = m
    top = lo
    lo, hi = arb(0), top
    assert F(hi) < 0
    for _ in range(60):
        m = ((lo + hi) / 2).mid()
        v = F(m)
        if v > 0: lo = m
        elif v < 0: hi = m
        else: break
    assert (lo == 0 or F(lo) > 0) and F(hi) < 0
    d = hull(lo, hi)
    be, s, C, N, k, q = basic(d)
    b = (1 - k / K).sqrt()
    T = (k / K).sqrt() / b * C
    cosh = 1 / (1 + T * T).sqrt()
    c = 1 - K / 3
    P = (1 - K / 3) * (A3 - Aarc(s, cosh)) - c * (A3 - Aarc(SQ3 / 2, cosh)) - (2 - K) / 3 * b * d
    return 6 * P / K

def up(x):  # upper endpoint as float-free arb
    return x.mid() + x.rad()
def dn(x):
    return x.mid() - x.rad()

def V4(nk=300, nt=500, nd=500):
    # table of mu at K'_i = 2 i/nk  (mu nondecreasing in K')
    Ks = [arb(2) * i / nk for i in range(1, nk + 1)]
    mu = [up(crit_lambda0(K)) for K in Ks]
    ok = True
    triv = 2 * PI / (9 * SQ3)                 # sup <= 2 pi kappa'/(9 sqrt3) for kappa'<=3
    ds = rat_sub(0, A3, nd)
    worst = arb(0)
    for i in range(nd):
        # kappa in [K(ds[i]), K(ds[i+1])]
        Khi = up(params(ds[i + 1])[0])
        if not Khi < 3: Khi = arb(3)      # kappa < 3 always (proved by hand)
        if i == 0:
            j = 8 * SQ3 / 27                  # v(T_{1/3}) , s=0
        else:
            K, c, l, b0 = params(ds[i])
            j = 4 * (6 * Phi0(ds[i]) - l * PI) / K
        j = dn(j)
        for m in range(nt):
            t = hull(arb(m) / nt, arb(m + 1) / nt)
            t1 = arb(m) / nt
            r3 = (1 - t1 * t1) ** arb(1.5) if m else arb(1)
            if 2 * A3 * r3 < j:
                break                          # trivial bound v <= (2pi/3) rho^3 (monotone in t)
            x1 = arb(m + 1) / nt               # endpoints for monotone pieces
            Amin = (1 - x1).sqrt() / (1 + x1) ** arb(1.5)
            # 1/kappa' = max(1/kappa , A(t)(1/kappa-(1-t)/3)+1/3) / 1 ... lower bound of nu/kappa
            low = Amin * (1 / Khi - (1 - t1) / 3) + arb(1) / 3
            inv = low if low < 1 / Khi else 1 / Khi
            inv = dn(inv)
            Kp = up(1 / inv)
            if Kp < 2:
                idx = int(float((Kp * nk / 2).floor().mid()))
                while idx < nk and not Kp < Ks[idx]: idx += 1
                bound = 3 * r3 * mu[idx] if idx < nk else 3 * r3 * triv
            else:                              # valid for every kappa'
                ex = up((arb(1) / 3 - 1 / Kp).max(arb(0)))
                bound = 3 * r3 * (triv + 2 * PI * ex)
            if not bound < j:
                ok = False; print("fail", i, m, float(Khi.mid()), float(t1.mid()), bound, j); return False
            if bound / j > worst: worst = (bound / j).mid()
    print("   worst ratio in (V4):", worst)
    return ok

if __name__ == "__main__":
    print("(V1) uniqueness inequality      ", V1(), flush=True)
    print("(V2) sign of lambda             ", V2(), flush=True)
    print("(V3) crude bounds for kappa>=2  ", V3(), flush=True)
    print("(V4) origin outside the simplex ", V4(), flush=True)
    print("(V5) 6 Phi0 > 2 pi lambda^+     ", V5(), flush=True)
