#!/usr/bin/env python3
"""Ball-arithmetic checks (A1)-(A4) for PROOF.md (Tanner's Conjecture 1 in dimension four, middle range).
Needs python-flint.  Every comparison used is between arb balls (certified)."""
import sys, time
from flint import arb, ctx
ctx.prec = 100
PI = arb.pi(); S2 = arb(2).sqrt(); S3 = arb(3).sqrt(); T3 = arb(1)/3
def Q(a, b=1): return arb(a)/arb(b)
def hull(a, b): return a.union(b)
def lo(x): return x.lower()
def hi(x): return x.upper()
def pos0(x):
    """enclosure of max(x,0)"""
    l, h = lo(x), hi(x)
    if l >= 0: return x
    if h <= 0: return arb(0)
    return hull(arb(0), h)

# --- the analytic function B(v)=int_0^1 t^2/(1+v t^2) dt, v>=0; decreasing, and -B' decreasing ----------------------
def B_pt(v):
    """v = exact nonnegative arb point"""
    if v < Q(1, 50):
        s = arb(0); t = arb(1)
        for k in range(24): s += t/(2*k+3); t *= -v
        return s + hull(arb(0), t/51)          # alternating series, terms decreasing
    r = v.sqrt(); return (1 - r.atan()/r)/v
def mB1_pt(v):
    """-B'(v) = int t^4/(1+v t^2)^2 dt"""
    if v < Q(1, 50):
        s = arb(0); t = arb(1)
        for k in range(24): s += (k+1)*t/(2*k+5); t *= -v
        return s + hull(arb(0), 25*t/53)
    # d/dv[(1-atan(r)/r)/v]:  B' = -B/v + (atan(r)/r - 1/(1+v))/(2 v^2)
    r = v.sqrt(); a = r.atan()/r
    return (1-a)/v**2 - (a - 1/(1+v))/(2*v**2)
def B(v):
    l, h = arb(max(lo(v), arb(0))), hi(v); return hull(B_pt(h), B_pt(l))
def mB1(v):
    l, h = arb(max(lo(v), arb(0))), hi(v); return hull(mB1_pt(h), mB1_pt(l))

# --- numbers with first derivative -----------------------------------------------------------------------------------
class D:
    __slots__ = ('v', 'd')
    def __init__(s, v, d=0): s.v = arb(v); s.d = arb(d)
    def __add__(s, o): o = o if isinstance(o, D) else D(o); return D(s.v+o.v, s.d+o.d)
    __radd__ = __add__
    def __neg__(s): return D(-s.v, -s.d)
    def __sub__(s, o): return s + (-(o if isinstance(o, D) else D(o)))
    def __rsub__(s, o): return (-s) + o
    def __mul__(s, o): o = o if isinstance(o, D) else D(o); return D(s.v*o.v, s.v*o.d+s.d*o.v)
    __rmul__ = __mul__
    def inv(s): return D(1/s.v, -s.d/s.v**2)
    def __truediv__(s, o): return s*(o.inv() if isinstance(o, D) else 1/arb(o))
    def __rtruediv__(s, o): return s.inv()*o
def dB(v): return D(B(v.v), -mB1(v.v)*v.d)
def dsqrt(z): r = z.v.sqrt(); return D(r, z.d/(2*r))

# --- functions of x (facet inradius ratio) ---------------------------------------------------------------------------
def uval(x): return pos0(1-3*x*x).sqrt()
def L_(x, y2):  # x: D
    return 1/(S2*x) - (1-x*x)*dB(y2)/(2*S2*x*x*x)
def y2_(x):
    z = 1-3*x*x; zp = pos0(z.v); dz = z.d if lo(z.v) > 0 else hull(z.d, arb(0))
    return D(zp, dz)/(2*x*x)
def u3_(x):
    u = uval(x.v); return D(u**3, -9*x.v*u*x.d)
def alpha(x):      # area of T-face in the disc:  pi(1-x^2) - 3 u^3 L(x)
    return PI*(1-x*x) - 3*u3_(x)*L_(x, y2_(x))
def eta(x): return (uval(x)/(S2*x)).atan()
def dp(x): return 8*PI - 24*eta(x)
def p_pt(x):       # exact point x in [1/3,1)
    if x*x > T3: return 4*PI*(2*x-1)
    s2 = 1-x*x; A = ((-T3-x*x)/s2).acos(); Bc = (x*(1+T3)/(s2.sqrt()*(1-Q(1, 9)).sqrt())).acos()
    return 4*PI*(2*x-1) + 12*(PI-A-2*Bc*x)
_pc = {}
def p_cached(m):
    s = m.str(40, radius=False)
    if s not in _pc: _pc[s] = p_pt(m)
    return _pc[s]
def p(x):          # x : D ; mean value form
    X = x.v; m = arb(X.mid())
    if m < Q(1, 3): m = hull(m, m)+0
    dX = pos0(dp(X))
    if lo(m) <= hi(T3): v = pos0(dX*(X-T3))      # p(1/3)=0
    else: v = pos0(p_cached(m) + dX*(X-m))
    return D(v, dX*x.d)
def q(x): return (p(x) + 4*x*alpha(x))/3
def kf(x):
    P = p(x); return 3*P/(P + 4*x*alpha(x))
def kappa(x0):     # x0 arb
    X = D(x0, 1); r = kf(X)*(1+Q(3, 5)*X*X); return r
def Y(kap, X):
    """returns Y(kap,x) and dY/dx as D; X arb interval"""
    x = D(X, 1); r2 = kf(x)/kap; w = 1-kap/4
    y2 = y2_(x); z = 2*x*x*y2              # z = u^2
    e2 = 1 - r2*(1-3*x*x)                 # = b^2+3x^2 rho^2, valid for every x
    M = 1 - r2*(1-x*x); e = dsqrt(e2); sg = S2*x/e; sg2 = 2*x*x/e2
    H = -M/(S2*x*e2) + (1-x*x)*dB(y2)/(2*S2*x*x*x) - sg*r2*dB(r2*z/e2)/(e*e2)
    N = w*((1-x*x)*PI/3 + u3_(x)*H) + M*kap*alpha(x)/12
    v = 3*sg2*r2                          # atanc(sqrt v)=1-v B(v)
    return N/(S3*sg2*(1 - v*dB(v)))
def positive_domain(kap, X):
    """True if the box lies outside the domain b^2>=0, i.e. k(x)>kap"""
    return kf(D(X, 1)).v > kap

def x0_of(b0): return (Q(5, 3)*b0*b0/(1-b0*b0)).sqrt()

def check_A12(bl, bh, N):
    """(A1) lambda>=0, 0<kappa<3;  (A2) the sign condition for Y"""
    xl, xh = x0_of(bl), x0_of(bh); nb = 0; minlam = arb(9); 
    for i in range(N):
        a = xl+(xh-xl)*i/N; b = xl+(xh-xl)*(i+1)/N; X0 = hull(arb(lo(a)), arb(hi(b)))
        m = arb(X0.mid()); kd = kappa(X0); kap = kappa(m).v + kd.d*(X0-m)
        if not (kap > 0 and kap < 3): return False, 'kappa', i
        # c(x0)=Y(kappa(x0),x0): mean value in x0 is awkward, enclose Y(kap,.) in mean value form at m
        def Yval(X):
            mm = arb(X.mid()); YY = Y(kap, X); return Y(kap, mm).v + YY.d*(X-mm)
        c = Yval(X0); lam = 1-kap/4-c
        if not lam > 0: return False, 'lambda', i, lam
        minlam = min(minlam, lo(lam))
        stack = [(T3, arb(1))]; 
        while stack:
            s, t = stack.pop(); X = hull(arb(lo(s)), arb(hi(t))); nb += 1
            ok = False
            try:
                if positive_domain(kap, X): ok = True
                else:
                    yy = Y(kap, X)
                    if yy.d < 0: ok = True
                    elif X > X0 and (yy.v < c or Yval(X) < c): ok = True
            except (ZeroDivisionError, ValueError): ok = False
            if not ok:
                if t-s < Q(1, 10**6): return False, 'A2', i, X, yy.v, yy.d, c
                mid = arb(((s+t)/2).mid()); stack += [(mid, t), (s, mid)]
    return True, nb, minlam

def s0v0(bl, bh, N):
    """tables on a grid b_i of enclosures of s(T_b)=int_{1/4}^b 5 rho p db, v(T_b)=5 sqrt5/384+int 5 rho^3 q db"""
    s = arb(0); v = 5*arb(5).sqrt()/384; out = {}
    def f(b):
        x = x0_of(b); x = hull(arb(max(lo(x), lo(T3))), arb(hi(x))); r = (1-b*b).sqrt(); X = D(x, 1); return 5*r*p(X).v, 5*r**3*q(X).v
    g = Q(1, 4); h = (bh-g)/N
    for i in range(N):
        a = g+h*i; b = g+h*(i+1); F = f(hull(arb(lo(a)), arb(hi(b)))); s += h*F[0]; v += h*F[1]; out[i+1] = (b, s, v)
    return out

def check_A3(bl, bh, NK=260, NX=3000, NH=250, NB=700, mult=Q(7, 5)):
    """(A3): m int_0^1 rho^3 j3(m rho^2)dh < m v0 - s0 with m = mult*kappa(b0), b0 in [bl,bh]"""
    xs = [T3+(1-T3)*i/NX for i in range(NX+1)]
    P = [arb(0)]+[p_pt(x) for x in xs[1:-1]]+[4*PI]; A = [alpha(D(arb(x) if i else hull(T3, T3), 1)).v for i, x in enumerate(xs[:-1])]+[arb(0)]
    QQ = [(P[i]+4*xs[i]*A[i])/3 for i in range(NX+1)]
    qh = [float(hi(z))*(1+1e-12) for z in QQ]; pl = [max(0., float(lo(z))*(1-1e-12)) for z in P]
    Kmax = 4.5
    J = []                                   # J[i] >= j3(k) for all k<=K_i, K_i=Kmax*i/NK
    for i in range(NK+1):
        K = max(Kmax*i/NK, 1e-9)*(1+1e-12); J.append(max(qh[j+1]-pl[j]/K for j in range(NX))*(1+1e-12))
    import math
    def j3up(k): return J[min(NK, int(math.ceil(k/Kmax*NK*(1+1e-12))))]
    tab = s0v0(bl, bh, NB); worst = 0
    prev = None
    for i in range(1, NB+1):
        b, s, v = tab[i]
        if prev is not None and b > bl:
            a, sa, va = prev                 # b0 in [a,b]: monotone s0,v0,kappa ; kappa increasing in b0
            kl = kappa(x0_of(a)).v*mult; kh = kappa(x0_of(b)).v*mult
            # m v0 - s0 = m (v0 - s0/m) >= m*(va - s_b/kl) ; left/m increasing in m
            khf = float(hi(kh))*(1+1e-12); 
            I = sum((1-(j/NH)**2)**1.5*j3up(min(khf*(1-(j/NH)**2), Kmax)) for j in range(NH))/NH*(1+1e-9)
            if khf >= Kmax: return False, 'K'
            r = arb(I)/(va-s/kl); worst = max(worst, float(hi(r)))
            if not r < 1: return False, 'A3', float(b.mid()), float(hi(r))
        prev = (b, s, v)
    return True, worst

if __name__ == '__main__':
    t0 = time.time()
    r = check_A12(Q(3, 10), Q(483, 1000), int(sys.argv[1]) if len(sys.argv) > 1 else 400); print('(A1),(A2) b0 in [0.300,0.483]:', r[0], r[1:], '%.0fs' % (time.time()-t0), flush=True)
    r = check_A3(Q(35, 100), Q(483, 1000)); print('(A3) b0 in [0.350,0.483]:', r[0], 'worst ratio', r[1:], '%.0fs' % (time.time()-t0), flush=True)
