"""Rigorous (ball arithmetic) checks of the scalar inequalities in PROOF.md, Section 6.
  python verify_scalar.py table        part (b),(c): all d >= 1000, r/d in [0.01, 0.8]
  python verify_scalar.py range D0 D1  part (e): every D0 <= d <= D1, every odd k=d-r >= 5, r >= 1
"""
import sys, math
from flint import arb, ctx, fmpq
ctx.prec = 80
PI = arb.pi()
def yes(b):
    """b is an arb comparison; flint returns True only if certain."""
    return bool(b)
def lnG(L):
    return L/2 + L/PI*(PI/L).atan() + (1 + (L/PI)**2).log()/2
def phi(x): return x/(x.exp() - 1)
def x_upper(rho):
    """float x with phi(x) <= rho certified, close to the solution of phi(x)=rho."""
    R = float(rho); lo, hi = 1e-12, 60.0
    for _ in range(60):
        m = (lo + hi)/2
        if m/math.expm1(m) > R: lo = m
        else: hi = m
    x = arb(hi*(1 + 1e-9))
    if not yes(phi(x) <= rho): raise ValueError('x_upper: bound not certified')
    return x
def condA(rho, sig):
    """x_rho <= ln G"""
    L = ((1 + 2*sig)/(1 - 2*sig)).log()
    return yes(phi(lnG(L)) <= rho)
def condB(rho_lo, rho_hi, sig, inv_d):
    """(B1)-(B3) for all r/d in [rho_lo,rho_hi], lambda_2/d >= sig, 1/d <= inv_d"""
    x = x_upper(rho_lo); w = (1 - (-x).exp())/x
    eL = (1 + 2*sig)/(1 - 2*sig); G = lnG(eL.log()).exp()
    b1 = w*G*(2*sig - inv_d) >= 1
    b2 = w*G >= 2
    b3 = rho_lo*w*eL*(arb(1)/2 + sig - inv_d)/(arb(1)/2 - sig + inv_d) >= 1
    return yes(b1) and yes(b2) and yes(b3)
def sig_low(eps):
    return eps/4 - arb(1)/800 + (eps/12 - eps**2/48 - 1/(2*(1000*eps - 3))).sqrt()
def table():
    q = lambda n: arb(fmpq(n, 1000))
    A = list(range(500, 801, 10)); B = list(range(10, 501, 5))
    ok = all(condA(q(p), sig_low(1 - q(p2))) for p, p2 in zip(A, A[1:]))
    print("A: r/d in [0.5,0.8], step 0.01, d >= 1000:", ok)
    ok2 = all(condB(q(p), q(p2), sig_low(1 - q(p2)), arb(1)/1000) for p, p2 in zip(B, B[1:]))
    print("B: r/d in [0.01,0.5], step 0.005, d >= 1000:", ok2)
def lam2_low(d, k):
    a1 = arb(d - 1)/2
    p2 = arb(k*(k - 1)*(d + 1))/12
    p4 = arb((d + 1)*k*(k - 1)*(5*(d + 1)*(4*k - 6) - 2*(k - 2)*(k - 3)))/1440
    t1 = a1*a1; t2 = (p4/2).sqrt(); top = t1 if yes(t1 < t2) else t2
    N = (k - 3)//2
    rad = (p2/2 - top)/N - arb(N*N - 1)/12
    triv = arb(k - 3)/2
    if not yes(rad > 0): return triv
    X = arb(N - 1)/2 + rad.sqrt()
    return X if yes(X > triv) else triv
def rng(D0, D1):
    bad = []; cnt = 0
    for d in range(D0, D1 + 1):
        for k in range(5, d, 2):
            r = d - k; rho = arb(r)/d; sig = lam2_low(d, k)/d; cnt += 1
            if 2*r >= d: ok = condA(rho, sig)
            else: ok = condB(rho, rho, sig, arb(1)/d) or condA(rho, sig)
            if not ok: bad.append((d, r))
    print("range", D0, D1, "pairs", cnt, "failures", len(bad), bad[:10])
if __name__ == "__main__":
    if sys.argv[1] == "table": table()
    else: rng(int(sys.argv[2]), int(sys.argv[3]))
