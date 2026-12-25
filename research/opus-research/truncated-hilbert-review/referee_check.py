#!/usr/bin/env python3
"""Referee's own construction (independent of the author's check.py; 120-digit floating point, not a proof).

Differences from the author's script:
 * nu comes from Lagrange interpolation at the extreme points of a Chebyshev polynomial, not from M. Riesz's formula:
   N = n (n odd) or n-1 (n even), nodes x_k = cos(k pi/N), nu = sum_k l_k'(0) delta_{x_k}. Its mass is N <= n.
 * the function tested is the C_c^infty one: f convolved with the bump exp(-1/(1-(x/eps)^2)), eps = t/20.
 * several pairs I, J: gap, overlap, touching, J inside I, common endpoint; the author's Step 5 picks x0, rho.
 * the moments are integrated directly from the piecewise linear f.
Run: python referee_check.py
"""
from mpmath import mp, mpf, pi, cos, exp, log, sqrt, nstr, matrix
import mpmath
mp.dps = 120

def nu(n):
    N = n if n % 2 else n-1
    xs = [cos(k*pi/N) for k in range(N+1)]
    out = []
    for k, xk in enumerate(xs):                       # l_k'(0) = l_k(0) * sum_{j!=k} 1/(0-x_j)
        p = mpf(1); s = mpf(0)
        for j, xj in enumerate(xs):
            if j != k:
                p *= -xj/(xk-xj); s -= 1/xj
        out.append((xk, p*s))
    return sorted(out)

GL = {}
def gauss(k):
    if (k, mp.dps) not in GL:                                 # Gauss-Legendre nodes by Newton
        r = []
        for i in range(k):
            x = cos(pi*(i+mpf(3)/4)/(k+mpf(1)/2))
            for _ in range(12):
                p0, p1 = mpf(1), x
                for j in range(2, k+1): p0, p1 = p1, ((2*j-1)*x*p1-(j-1)*p0)/j
                d = k*(x*p1-p0)/(x*x-1); x -= p1/d
            r.append((x, 2/((1-x*x)*d*d)))
        GL[k, mp.dps] = r
    return GL[k, mp.dps]
def integ(g, a, b, k): return (b-a)/2*sum(w*g((a+b)/2+(b-a)/2*x) for x, w in gauss(k))

# discretised even bump on (-1,1): trapezoidal rule is spectrally accurate for it
M = 40
B = [(mpf(j)/M, exp(-1/(1-(mpf(j)/M)**2))) for j in range(-M+1, M)]
Z = sum(w for _, w in B); B = [(x, w/Z) for x, w in B]

PAIRS = [("gap      I=(0,1),J=(2,3)", (0, 1), (2, 3)), ("gap      I=(-1,1),J=(2,3)", (-1, 1), (2, 3)), ("overlap  I=(0,3),J=(-1,1)", (0, 3), (-1, 1)),
         ("overlap  I=(0,1),J=(-1,9/10)", (0, 1), (-1, mpf(9)/10)), ("touching I=(0,1),J=(1,2)", (0, 1), (1, 2)),
         ("J in I   I=(0,4),J=(1,2)", (0, 4), (1, 2)), ("J in I, common end I=(0,1),J=(0,1/2)", (0, 1), (0, mpf(1)/2))]
def place(I, J):
    """largest component (a,b) of I minus closure(J); need [x0-2r,x0+2r] in I, (x0-4r,x0+4r) disjoint from J"""
    a, b = map(mpf, I); c, d = map(mpf, J)
    comps = [(u, v) for u, v in ((a, min(b, c)), (max(a, d), b)) if v > u]
    u, v = max(comps, key=lambda z: z[1]-z[0]); x0 = (u+v)/2; r = (v-u)/8
    assert a < x0-2*r and x0+2*r < b and (x0+4*r <= c or x0-4*r >= d)
    return x0, r

for m in (1, 2, 3, 5, 9, 14, 20, 30):
    n = m+1; h = sqrt(mpf(n)); t = 1/mpf(n); eps = t/20; N = nu(n)
    for k in range(n+1):                               # (3) of the text
        assert abs(sum(w*x**k for x, w in N) - (1 if k == 1 else 0)) < mpf(10)**-90
    mass = sum(abs(w) for _, w in N); assert mass <= n*(1+mpf(10)**-90)
    # q(x) = h int_{x-t}^{x} psi, psi = -nu((-inf,.]):  q = -h sum w clip(x-xi,0,t)
    q = lambda x: -h*sum(w*min(max(x-xi, 0), t) for xi, w in N)
    br = sorted(set([mpf(0), t]+[x for x, _ in N]+[x+t for x, _ in N]))
    f = lambda x: (h if 0 <= x < t else mpf(0))-q(x)
    TV = 2*h; L2 = mpf(0); mom = [mpf(0)]*(m+3); supq = max(abs(q(x)) for x in br)
    for a, b in zip(br, br[1:]):
        TV += abs(q(b)-q(a)); L2 += integ(lambda x: f(x)**2, a, b, 4)
        for x, w in gauss(m//2+4):
            X = (a+b)/2+(b-a)/2*x; c = (b-a)/2*w*f(X)
            for k in range(m+3): mom[k] += c*X**k
    assert max(map(abs, mom[:m+1])) < mpf(10)**-90 and max(map(abs, mom[m+1:])) > mpf(10)**-40
    assert supq <= h/2 and TV <= 3*h*(1+mpf(10)**-90) and L2 >= mpf(1)/4
    # smoothed function g = f*phi_eps: norm by composite Gauss, variation by the bound |g|_TV <= |f|_TV
    feps = lambda x: sum(w*f(x-eps*u) for u, w in B)
    cuts = sorted(set([z+s*eps for z in br for s in (-1, 0, 1)])); mp.dps = 20
    Lg = sqrt(sum(integ(lambda x: feps(x)**2, a, b, 6) for a, b in zip(cuts, cuts[1:]) if b > a)); mp.dps = 120
    L = lambda s: s*log(s)-s
    def Hf(y): # closed form for |y|>=4
        s = h*(log(y)-log(y-t)) if y > 0 else h*(log(-y)-log(t-y))
        G = (lambda x: L(y-x)) if y > 0 else (lambda x: -L(x-y))
        # -int q/(y-x) dx = -int q'(x) log|y-x| dx, q' = -h w on (xi,xi+t); primitive of log|y-x| is -G
        return (s - h*sum(w*(G(xi+t)-G(xi)) for xi, w in N))/pi
    Hg = lambda y: sum(w*Hf(y-eps*u) for u, w in B)
    print("m=%d  mass nu=%s (n=%d)  sup|q|/h=%s  TV/h=%s  ||f||=%s  ||g||=%s" %
          (m, nstr(mass, 6), n, nstr(supq/h, 4), nstr(TV/h, 5), nstr(sqrt(L2), 5), nstr(Lg, 5)))
    for name, I, J in PAIRS:
        x0, r = place(I, J); a, b = (mpf(J[0])-x0)/r, (mpf(J[1])-x0)/r
        mid = [a+(b-a)*mpf(j)/4 for j in range(5)] ; mp.dps = 60
        val = sqrt(sum(integ(lambda y: Hg(y)**2, u, v, 8) for u, v in zip(mid, mid[1:]))); mp.dps = 120
        ratio = val/Lg; kap = TV/(sqrt(r)*Lg)
        assert ratio <= mpf(2)**-m and kap <= 7*sqrt(mpf(n)/r)
        print("   %-38s kappa=%-8s ||HF||_J/||F||=%-10s  -ln(ratio)/kappa=%-7s -ln(ratio)/(rho kappa^2)=%s" %
              (name, nstr(kap, 5), nstr(ratio, 4), nstr(-log(ratio)/kap, 4), nstr(-log(ratio)/(r*kap**2), 4)))
print("all assertions passed")
