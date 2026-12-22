#!/usr/bin/env python3
"""Certified checks (A1), (A2), (A3) for PROOF.md (Tanner's Conjecture 1 in dimension four, middle range).
Needs python-flint only.  All comparisons are between arb balls; enclosures on boxes come from Taylor expansions
with arb coefficients (remainder coefficient evaluated on the whole box).
Usage:  python3 verify_d4.py          (options: 'quick' = coarse smoke test of the code paths, not a proof)"""
import sys, time, math
from flint import arb, arb_series, ctx
ctx.prec = 90
PI = arb.pi(); S2 = arb(2).sqrt(); S3 = arb(3).sqrt(); T3 = arb(1)/3
def Q(a, b=1): return arb(a)/arb(b)
def hull(a, b): return a.union(b)
def lo(x): return x.lower()
def hi(x): return x.upper()
def cst(a): return arb_series([a])
def c0(s): return s[0]
KB = 60
def Bser(v):
    """B(v)=int_0^1 t^2/(1+v t^2)dt = sum (-v)^k/(2k+3) = (1-atan(sqrt v)/sqrt v)/v, composed with the series v"""
    a = c0(v); n = ctx.cap
    if abs(a) < Q(1, 10):
        # Taylor coefficients at a of the polynomial part, plus Cauchy bound for the tail (|z|<=1/2: tail<=2^-59)
        co = []
        for j in range(n):
            s = arb(0); b = arb(1)
            for k in range(j, KB):
                s += b*math.comb(k, j)*(-1 if k % 2 else 1)/(2*k+3); b *= a
            co.append(s + arb(0, 1)*arb(2)**(-59)*Q(5, 2)**j)
        d = v - cst(a); r = cst(co[-1])
        for c in reversed(co[:-1]): r = r*d + cst(c)
        return r
    r = v.sqrt(); return (1 - r.atan()/r)/v
def dBser(v):
    """B'(v); from v B = 1 - atan(sqrt v)/sqrt v  one gets  B' = (1/(1+v) - 3B)/(2v)"""
    a = c0(v); n = ctx.cap
    if abs(a) < Q(1, 10):
        co = []
        for j in range(n):
            s = arb(0); b = arb(1)
            for k in range(j, KB):
                s += b*math.comb(k, j)*(k+1)*(1 if k % 2 else -1)/(2*k+5); b *= a
            co.append(s + arb(0, 1)*arb(2)**(-53)*Q(5, 2)**j)
        d = v - cst(a); r = cst(co[-1])
        for c in reversed(co[:-1]): r = r*d + cst(c)
        return r
    return (1/(1+v) - 3*Bser(v))/(2*v)
def ddBser(v):
    """B'' : differentiate 2v B' = 1/(1+v) - 3B :  2v B'' = -1/(1+v)^2 - 5 B' """
    a = c0(v); n = ctx.cap
    if abs(a) < Q(1, 10):
        co = []
        for j in range(n):
            s = arb(0); b = arb(1)
            for k in range(j, KB):
                s += b*math.comb(k, j)*(k+1)*(k+2)*(-1 if k % 2 else 1)/(2*k+7); b *= a
            co.append(s + arb(0, 1)*arb(2)**(-47)*Q(5, 2)**j)
        d = v - cst(a); r = cst(co[-1])
        for c in reversed(co[:-1]): r = r*d + cst(c)
        return r
    return (-1/((1+v)*(1+v)) - 5*dBser(v))/(2*v)

class H:
    """a + b e1 + c e2 + d e1 e2,  e1^2=e2^2=0  (e1: d/dx, e2: d/dkappa); entries are arb_series"""
    __slots__ = 'abcd'
    def __init__(s, a, b=None, c=None, d=None):
        z = arb_series([0]); s.a = a; s.b = z if b is None else b; s.c = z if c is None else c; s.d = z if d is None else d
    @staticmethod
    def w(o): return o if isinstance(o, H) else H(cst(arb(o)))
    def __add__(s, o): o = H.w(o); return H(s.a+o.a, s.b+o.b, s.c+o.c, s.d+o.d)
    __radd__ = __add__
    def __neg__(s): return H(-s.a, -s.b, -s.c, -s.d)
    def __sub__(s, o): return s+(-H.w(o))
    def __rsub__(s, o): return H.w(o)+(-s)
    def __mul__(s, o):
        if not isinstance(o, H): o = arb(o); return H(s.a*o, s.b*o, s.c*o, s.d*o)
        return H(s.a*o.a, s.a*o.b+s.b*o.a, s.a*o.c+s.c*o.a, s.a*o.d+s.b*o.c+s.c*o.b+s.d*o.a)
    __rmul__ = __mul__
    def fn(s, f, f1, f2): return H(f, f1*s.b, f1*s.c, f1*s.d+f2*s.b*s.c)
    def inv(s): i = 1/s.a; i2 = i*i; return s.fn(i, -i2, 2*i2*i)
    def __truediv__(s, o): return s*(o.inv() if isinstance(o, H) else 1/arb(o))
    def __rtruediv__(s, o): return s.inv()*o
    def sqrt(s): r = s.a.sqrt(); i = 1/(2*r); return s.fn(r, i, -i/(2*s.a))
    def B(s): return s.fn(Bser(s.a), dBser(s.a), ddBser(s.a))

# ---- x-dependent building blocks.  branch 'L': x=sqrt((1-u^2)/3), series variable u in [0,sqrt(2/3)];  'R': u=0, variable x
def p_pt(x):       # 4 pi(2x-1)+12(pi-A-2Bx), exact point x in (1/3,1)
    if x*x >= T3: return 4*PI*(2*x-1)
    s2 = 1-x*x; A = ((-T3-x*x)/s2).acos(); Bc = (x*(1+T3)/(s2.sqrt()*(1-Q(1, 9)).sqrt())).acos()
    return 4*PI*(2*x-1) + 12*(PI-A-2*Bc*x)
def blocks(branch, s):
    """returns H-numbers x, z=u^2, u3, alpha, k for the series s (s = c+t)"""
    if branch == 'R':
        x = H(s, cst(arb(1))); z = H(cst(arb(0))); u3 = z
        P = H(4*PI*(2*s-1), cst(8*PI)); al = PI*(1-x*x)
        return x, z, u3, al, 3*P/(P+4*x*al), P
    xs = ((1-s*s)/3).sqrt(); x = H(xs, cst(arb(1)))
    z = H(s*s, -6*xs); u3 = H(s*s*s, -9*xs*s)
    et = (s/(S2*xs)).atan(); dp = 8*PI-24*et                       # dp/dx
    ig = (dp*(-s/(3*xs))).integral()                               # dp/du
    c = c0(s); m = arb(c.mid()); xm = ((1-m*m)/3).sqrt()
    base = (p_pt(xm) if m > Q(1, 10**6) else 4*PI*(2*xm-1)+hull(arb(0), 24*m**3)) if xm*xm > Q(1, 9) else arb(0)
    if c.rad() > 0:                                                # mean value form for the constant term
        cc = arb_series([c]); xx = ((1-c*c)/3).sqrt(); base = base + (8*PI-24*(c/(S2*xx)).atan())*(-c/(3*xx))*(c-m)
    P = H(ig+cst(base), dp)
    y2 = z/(2*x*x); L = 1/(S2*x) - (1-x*x)*y2.B()/(2*S2*x*x*x); al = PI*(1-x*x)-3*u3*L
    return x, z, u3, al, 3*P/(P+4*x*al), P
def Yfun(bl, kap):
    x, z, u3, al, k, _ = bl
    r2 = k/kap; w = 1-kap/4; e2 = 1-r2*(1-3*x*x); M = 1-r2*(1-x*x); e = e2.sqrt(); sg = S2*x/e; sg2 = 2*x*x/e2
    N = w*((1-x*x)*PI/3)+M*kap*al/12
    if c0(z.a) != 0 or z.a.length() > 1:
        y2 = z/(2*x*x)
        HH = -1*M/(S2*x*e2)+(1-x*x)*y2.B()/(2*S2*x*x*x)-sg*r2*(r2*z/e2).B()/(e*e2)
        N = N+w*u3*HH
    v = 3*sg2*r2
    return N/(S3*sg2*(1-v*v.B()))
K = 5
def taylor(F, c, w):
    """F: series -> list of series.  enclosure of each on [c-w,c+w]"""
    ctx.cap = K+1; box = c+arb(0, 1)*w
    Fb = F(arb_series([box, 1])); rem = [f[K] for f in Fb]
    Fm = F(arb_series([c, 1])); h = arb(0, 1)*w; out = []
    for f, r in zip(Fm, rem):
        t = r*h**K
        for j in range(K): t += f[j]*(h**j if j else arb(1))
        out.append(t)
    return out
def Yx_box(branch, c, w, km, dk):
    """enclosures of Y_x and k(x) for x in the box, kappa in [km-dk,km+dk]"""
    kbox = km+arb(0, 1)*dk
    a = taylor(lambda s: (lambda b: [Yfun(b, H(cst(km))).b, b[4].a])(blocks(branch, s)), c, w)
    b = taylor(lambda s: [Yfun(blocks(branch, s), H(cst(kbox), None, cst(arb(1)))).d], c, w)
    return a[0]+arb(0, 1)*dk*b[0], a[1]
Umax = Q(2, 3).sqrt()
def check_A2(kl, kh, NK, minw):
    """Y_x(kappa,x)<0 for kappa in [kl,kh], 1/3<=x<=1, k(x)<=kappa.   returns (ok, boxes)"""
    n = 0; stack = [('L', arb(0), arb(1), (kl+(kh-kl)*i/NK), (kl+(kh-kl)*(i+1)/NK)) for i in range(NK)]
    stack += [('R', arb(0), arb(1), q[3], q[4]) for q in stack]
    while stack:
        br, s, t, a, b = stack.pop(); n += 1
        if br == 'L': c = Umax*(s+t)/2; w = Umax*(t-s)/2
        else: x1 = 1/S3; c = x1+(1-x1)*(s+t)/2; w = (1-x1)*(t-s)/2
        c = arb(c.mid()); w = arb(hi(w))*(1+Q(1, 10**9))+Q(1, 10**15); km = arb(((a+b)/2).mid()); dk = arb(hi((b-a)/2))*(1+Q(1, 10**9))+Q(1, 10**15)
        try: d, k = Yx_box(br, c, w, km, dk)
        except (ValueError, ZeroDivisionError): d = k = arb('nan')
        if d < 0 or k > km+dk: continue
        if t-s < minw: return False, (br, float(c.mid()), float(km.mid()), d, k)
        if t-s > Q(1, 40) or (b-a)/(t-s) < Q(1, 2): m = arb(((s+t)/2).mid()); stack += [(br, s, m, a, b), (br, m, t, a, b)]
        else: m = arb(((a+b)/2).mid()); stack += [(br, s, t, a, m), (br, s, t, m, b)]
    return True, n

def x0_of(b0): return (Q(5, 3)*b0*b0/(1-b0*b0)).sqrt()
def kappa_of(b0):   # b0 exact point: enclosure of kappa = k(x0)(1+3x0^2/5)
    x = x0_of(b0); ctx.cap = 1
    if x*x > T3: b = blocks('R', arb_series([x]))
    else: b = blocks('L', arb_series([(1-3*x*x).sqrt()]))
    return c0(b[4].a)*(1+Q(3, 5)*x*x)
def check_A1(bl, bh, N):
    """0<kappa<3, lambda=1-kappa/4-Y(kappa(x0),x0)>0 on [bl,bh]"""
    xl, xh = x0_of(bl), x0_of(bh); x1 = 1/S3; mn = None
    jobs = []
    ul = (1-3*xl*xl).sqrt()
    if xh > x1: jobs += [('L', ul*i/N, ul*(i+1)/N) for i in range(N)]+[('R', x1+(xh-x1)*i/N, x1+(xh-x1)*(i+1)/N) for i in range(N)]
    else: uh = (1-3*xh*xh).sqrt(); jobs += [('L', uh+(ul-uh)*i/N, uh+(ul-uh)*(i+1)/N) for i in range(N)]
    for br, s, t in jobs:
        c = arb(((s+t)/2).mid()); w = arb(hi((t-s)/2))*(1+Q(1, 10**9))+Q(1, 10**15)
        def F(ser):
            b = blocks(br, ser); x = b[0].a; kap = b[4].a*(1+Q(3, 5)*x*x); return [1-kap/4-Yfun(b, H(kap)).a, kap]
        lam, kap = taylor(F, c, w)
        if not (lam > 0 and kap > 0 and kap < 3): return False, br, float(c.mid()), lam, kap
        mn = lo(lam) if mn is None or lo(lam) < mn else mn
    return True, float(mn)

def pq_box(a, b):
    """enclosures of rho p(x0(b)), rho^3 q(x0(b)) on [a,b] by monotonicity of p,q (increasing) and rho (decreasing)"""
    def P(z):
        x = x0_of(z); 
        if not x > T3+Q(1, 10**12): return arb(0), 3*S3*8*Q(1, 27)    # z=1/4: x=1/3, q(1/3)=8 sqrt3/27*... replaced below
        ctx.cap = 1; bl = blocks('R', arb_series([x])) if x*x > T3 else blocks('L', arb_series([(1-3*x*x).sqrt()]))
        p = c0(bl[5].a); return p, (p+4*x*c0(bl[3].a))/3
    pa, qa = P(a); pb, qb = P(b)
    if a <= Q(1, 4): qa = 8*S3/27                                     # volume of the regular tetrahedron in the unit ball
    ra, rb = (1-a*a).sqrt(), (1-b*b).sqrt()
    return hull(pa*rb, pb*ra), hull(qa*rb**3, qb*ra**3)
def check_A3(bl, bh, mult=Q(7, 5), NK=400, NX=4000, NH=300, NB=600):
    """m int_0^1 rho^3 j3(m rho^2) dh < m v0 - s0,  m = mult*kappa(b0),  rho=sqrt(1-h^2)"""
    pp, qq = [], []
    for i in range(NX+1):
        x = T3+(1-T3)*i/NX
        if i == 0: P, A = arb(0), 2/S3
        elif i == NX: P, A = 4*PI, arb(0)
        else:
            P = p_pt(arb(x.mid())); xm = arb(x.mid()); r2 = 1-xm*xm; a = S2*xm
            A = PI*r2 if xm*xm >= T3 else PI*r2-3*(r2*(a/r2.sqrt()).acos()-a*(r2-a*a).sqrt())
        pp.append(float(lo(P))*(1-1e-12)); qq.append(float(hi((P+4*x*A)/3))*(1+1e-12))
    Kmax = 3.2; J = []                 # J[i] >= j3(k) for every 0<k<=Kmax*i/NK   (j3 nondecreasing; p,q increasing)
    for i in range(1, NK+1):
        k = Kmax*i/NK*(1+1e-12); J.append(max(qq[j+1]-pp[j]/k for j in range(NX))*(1+1e-12))
    J = [J[0]]+J
    up = lambda k: J[max(1, int(math.ceil(k/Kmax*NK*(1+1e-12))))]
    g = Q(1, 4); h = (bh-g)/NB; s = arb(0); v = 25*arb(5).sqrt()/384; worst = 0; a = g; ka = None
    for i in range(1, NB+1):
        b = arb((g+h*i).mid()) if i < NB else bh; F = pq_box(a, b); s1 = s+5*(b-a)*F[0]; v1 = v+5*(b-a)*F[1]
        if b > bl:
            ka = kappa_of(a) if ka is None else ka; kb = kappa_of(b); kl, kh = ka*mult, kb*mult
            if not kh < Q(32, 10): return False, 'K range'
            khf = float(hi(kh))*(1+1e-12)
            I = sum((1-(j/NH)**2)**1.5*up(khf*(1-(j/NH)**2)) for j in range(NH))/NH*(1+1e-9)
            # b0 in [a,b]: v0>=v(a)=v, s0<=s(b)=s1, m in [kl,kh];  I >= int rho^3 j3
            r = arb(I)/(arb(lo(v))-arb(hi(s1))/kl)
            if not (r < 1 and r > 0): return False, float(b.mid()), r
            worst = max(worst, float(hi(r))); ka = kb
        s, v, a = s1, v1, b
    return True, worst, 's0,v0 at right end', float(s.mid()), float(v.mid())

if __name__ == '__main__':
    t0 = time.time(); quick = 'quick' in sys.argv
    bl, bl3, bh = Q(325, 1000), Q(35, 100), Q(483, 1000)
    kl, kh = lo(kappa_of(bl)), hi(kappa_of(bh)); print('kappa range', float(kl), float(kh))
    print('(A1)', check_A1(bl, bh, 60), '%.0fs' % (time.time()-t0), flush=True)
    print('(A3)', check_A3(bl3, bh), '%.0fs' % (time.time()-t0), flush=True)
    if not quick: print('(A2)', check_A2(arb(kl), arb(kh), 20, Q(1, 10**5)), '%.0fs' % (time.time()-t0), flush=True)
