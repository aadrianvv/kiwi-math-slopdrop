"""Independent recheck of PROOF.md Section 6 scalar inequalities; no shared code.  mpmath interval arithmetic (iv) decides; doubles only locate worst cases.
  python scalar_iv.py table     (b),(c): 30 + 98 intervals
  python scalar_iv.py range     (e): all 242748 pairs in doubles with margins; iv recheck of every pair with margin < 0.05 and of every 200th pair
  python scalar_iv.py uniform   (a),(d) constants"""
import sys, math
from mpmath import iv, mp
iv.prec = 100
class Dbl:   # double backend
    exp = staticmethod(math.exp); log = staticmethod(math.log); sqrt = staticmethod(math.sqrt); atan = staticmethod(math.atan); pi = math.pi
    num = staticmethod(lambda p, q=1: p/q); ok = staticmethod(lambda x: x)
class Ivl:
    exp = staticmethod(iv.exp); log = staticmethod(iv.log); sqrt = staticmethod(iv.sqrt)
    @staticmethod
    def atan(x):   # arctan for x > 0 by halving + alternating series (own enclosure; mpmath iv has no atan)
        k = 0
        while x.b > 0.1: x = x/(1 + iv.sqrt(1 + x*x)); k += 1
        s = iv.mpf(0); t = x
        for n in range(0, 40): s += (t if n % 2 == 0 else -t)/(2*n + 1); t = t*x*x
        return (s + iv.mpf([-1, 1])*t/81)*2**k
    pi = iv.pi; num = staticmethod(lambda p, q=1: iv.mpf(p)/q); ok = staticmethod(lambda x: x.a)
def xup(rho):    # float x >= x_rho; certified in iv by phi(x) <= rho when used with backend Ivl
    lo, hi = 0.0, 80.0
    for _ in range(70):
        m = (lo + hi)/2
        if m == 0 or m/math.expm1(m) > rho: lo = m
        else: hi = m
    return hi*(1 + 1e-10)
def margins(B, p, q, s, invd):
    """rho=p/q (lower end), s = lower bound for lambda_2/d. returns (A margin, B margin) as lower ends; >=0 means certified"""
    rho = B.num(p, q); x = xup(p/q)
    if B is Ivl: assert (iv.mpf(x)/(iv.exp(iv.mpf(x)) - 1)).b <= rho.a
    x = B.num(x); eL = (B.num(1, 2) + s)/(B.num(1, 2) - s); L = B.log(eL)
    lnG = L/2 + L/B.pi*B.atan(B.pi/L) + B.log(1 + (L/B.pi)*(L/B.pi))/2
    w = (1 - B.exp(-x))/x; wG = w*B.exp(lnG)
    b = [wG*(2*s - invd) - 1, wG/2 - 1, rho*w*eL*(B.num(1, 2) + s - invd)/(B.num(1, 2) - s + invd) - 1]
    return B.ok(lnG - x), min(B.ok(t) for t in b)
def S(B, p2, q):   # eps = 1 - p2/q
    e = B.num(q - p2, q); return e/4 - B.num(1, 800) + B.sqrt(e/12 - e*e/48 - 1/(2*(1000*e - 3)))
def lam2(B, d, k):   # (6.1), using the exact integers
    N = (k - 3)//2; P2 = k*(k - 1)*(d + 1)                       # p2 = P2/12
    P4 = (d + 1)*k*(k - 1)*(5*(d + 1)*(4*k - 6) - 2*(k - 2)*(k - 3))  # p4 = P4/1440
    U2 = B.sqrt(B.num(P4, 2880))
    best = B.num(k - 3, 2)
    for U in (B.num((d - 1)**2, 4), U2):                         # lambda_1^2 <= both, each gives a valid bound
        rad = (B.num(P2, 24) - U)/N - B.num(N*N - 1, 12)
        if B.ok(rad) > 0:
            c = B.num(N - 1, 2) + B.sqrt(rad)
            if B.ok(c) > B.ok(best): best = c
    return best
cmd = sys.argv[1]
if cmd == "table":
    A = min(margins(Ivl, p, 1000, S(Ivl, p + 10, 1000), iv.mpf(1)/1000)[0] for p in range(500, 800, 10))
    Bm = min(margins(Ivl, p, 1000, S(Ivl, p + 5, 1000), iv.mpf(1)/1000)[1] for p in range(10, 500, 5))
    print("table: min margin (A) %.5f, min margin (B) %.5f" % (float(A), float(Bm)))
if cmd == "range":
    n = rechecked = 0; mn = (9, 0, 0); mni = 9
    for d in range(150, 1001):
        for k in range(5, d, 2):
            n += 1; r = d - k; m = max(margins(Dbl, r, d, lam2(Dbl, d, k)/d, 1/d)); mn = min(mn, (m, d, r))
            if m < 0.05 or n % 200 == 0:
                rechecked += 1; mi = max(margins(Ivl, r, d, lam2(Ivl, d, k)/d, iv.mpf(1)/d)); assert mi > 0, (d, r); mni = min(mni, float(mi))
    print("range: pairs", n, "min margin (double)", mn, " iv rechecks", rechecked, "min iv margin %.5f" % mni)
if cmd == "uniform":
    i = iv.mpf; Z = lambda k: (k - 1 - iv.sqrt(i(2*(k - 1)*(2*k - 3))/k))/(k - 3)
    print("Z(5),Z(7),Z(9)", Z(5).a, Z(7).a, Z(9).a); v = iv.sqrt(i(89)); z90 = v*(v - 2)/(v*v - 2); v8 = iv.sqrt(i(8))
    assert Z(5).a > 0.326 and Z(7).a > 0.41 and (v8*(v8 - 2)/6).a > 0.38 and z90.a > 0.806
    for z, need in ((i('0.326'), i('0.0898')), (i('0.806'), i('0.2'))):
        c = 4*iv.sqrt(z/12); e = (c/(i('2.155') + c*c/iv.pi**2))**2; print("covers eps <=", e.a); assert e.a > need.b
    x = i('2.155'); assert (1 - x/2*i('0.2') + x*x/12*i('0.04')).b <= i('0.8').a
    R = i('0.01'); l = iv.log(1/R)
    g = iv.sqrt(i(2))*iv.exp(iv.pi/4)*iv.sqrt(i('0.49')); wG = (1 - R*R)*g/(2*iv.sqrt(R)*l)
    assert iv.log(i(49)).a > iv.pi.b and g.a > 2.16
    print("rho=0.01: wG >=", wG.a, " B1 >=", (wG*i('0.95')).a, " B3 >=", ((1 - R*R)*i('0.49')*i('0.97')/(6*R*l)).a)
