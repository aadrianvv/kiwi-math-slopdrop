"""Rigorous (ball arithmetic) existence certificates for the special blocks used in PROOF.md, section 4.
Needs python-flint.  Run: python verify_blocks.py     Every line must end in 'certified'.
For each c in {2,3,4,6} a 2x2 system F(p,R)=0 is shown to have a zero in an explicit box by the Krawczyk
test, and all strict inequalities needed in the proof are checked on the whole box."""
from flint import arb, ctx
ctx.prec = 160
Q = lambda p, q=1: arb(p) / arb(q)
PI = arb.pi()

class D:                                   # forward-mode dual numbers over arb, two variables
    def __init__(s, v, d=(0, 0)): s.v = arb(v); s.d = (arb(d[0]), arb(d[1]))
    @staticmethod
    def up(x): return x if isinstance(x, D) else D(x)
    def __add__(s, o): o = D.up(o); return D(s.v + o.v, (s.d[0] + o.d[0], s.d[1] + o.d[1]))
    __radd__ = __add__
    def __neg__(s): return D(-s.v, (-s.d[0], -s.d[1]))
    def __sub__(s, o): return s + (-D.up(o))
    def __rsub__(s, o): return D.up(o) + (-s)
    def __mul__(s, o):
        o = D.up(o); return D(s.v * o.v, tuple(s.v * o.d[i] + s.d[i] * o.v for i in (0, 1)))
    __rmul__ = __mul__
    def fn(s, f, g): return D(f, (g * s.d[0], g * s.d[1]))
def sqrt(x): r = x.v.sqrt(); return x.fn(r, 1 / (2 * r))
def sin(x): return x.fn(x.v.sin(), x.v.cos())
def cos(x): return x.fn(x.v.cos(), -x.v.sin())

def sys2(phi, R):
    """c=2: 15 points in R^4 x R^10; phi = shape parameter, R = x-radius."""
    s5 = arb(5).sqrt(); C, S = cos(phi), sin(phi); C2 = C * C - S * S
    y = lambda u: (1 - R * sqrt(2 - 2 * u)) * (1 - R * sqrt(2 - 2 * u))
    y00 = y(D(Q(-1, 4))); z = y(C); zq = y(-Q(1, 4) * C + s5 / 4 * S); zn = y(-Q(1, 4) * C - s5 / 4 * S)
    pq = y(-Q(1, 4) + s5 / 2 * (C * S)); pn = y(-Q(1, 4) - s5 / 2 * (C * S))
    w = y(C2); w1 = y(-Q(1, 4) * C2)
    g1, g2 = (s5 - 1) / 2, -(s5 + 1) / 2
    # non-trivial character block M1 of the squared y-distance matrix
    a, b1, b2 = -y00, z + g1 * zq + g2 * zn, z + g2 * zq + g1 * zn
    d1, d2, e = g1 * pq + g2 * pn, g2 * pq + g1 * pn, w - w1
    det = a * (d1 * d2 - e * e) - b1 * (b1 * d2 - e * b2) + b2 * (b1 * e - d1 * b2)
    # trivial block
    a00, a01, a11, a12 = 4 * y00, z + 2 * zq + 2 * zn, 2 * pq + 2 * pn, w + 4 * w1
    p = a11 + a12; Del = a00 * p - 2 * a01 * a01
    F2 = 5 * (p + 2 * a00 - 4 * a01) - 2 * Del          # sum of weights E = 2, i.e. s^2 = 1/4
    neg = {'M1[00]<0': a, 'a11-a12<0': a11 - a12, '4a00-8a01+2p<0': 4 * a00 - 8 * a01 + 2 * p,
           '-(2x2 minor)<0': -(a * d1 - b1 * b1), 'Delta (sign fixed)': Del,
           'R<=(1-h)/sqrt2': R - (1 - Q(1, 2).sqrt()) / arb(2).sqrt(), '2R<1': 2 * R - 1}
    return det, F2, neg

def sysm(c):
    """x on a circle: two regular m-gons, m=2c, at angles +-theta; n = 4c points in R^2 x R^(4c-3)."""
    m = 2 * c
    def f(th, R):
        y = lambda ch: (1 - R * ch) * (1 - R * ch)
        ya = [y(D(2 * (PI * t / m).sin())) for t in range(1, m)]
        yb = [y(2 * sin(th + PI * t / m)) for t in range(m)]
        def A(k): return sum((ya[t - 1] * (2 * PI * k * t / m).cos() for t in range(1, m)), D(0))
        def B(k):
            re = sum((yb[t] * (2 * PI * k * t / m).cos() for t in range(m)), D(0))
            im = sum((yb[t] * (2 * PI * k * t / m).sin() for t in range(m)), D(0))
            return re, im
        def absB(k): r, i = B(k); return sqrt(r * r + i * i)
        F1 = A(1) + absB(1); F2 = A(0) + B(0)[0] - 2 * m * (1 - Q(1, c))
        neg = {'A1-|B1|<0': A(1) - absB(1), 'A0-B0<0': A(0) - B(0)[0],
               'R<=(1-h)/sqrt2': R - (1 - (1 - Q(1, c)).sqrt()) / arb(2).sqrt(), '2R<1': 2 * R - 1}
        for k in range(2, c + 1):
            r, i = B(k)                     # |B_k| < -A_k  checked as |B_k|^2 - A_k^2 < 0 and A_k < 0
            neg['A%d<0' % k] = A(k); neg['|B%d|^2<A%d^2' % (k, k)] = r * r + i * i - A(k) * A(k)
        return F1, F2, neg
    return f

def certify(name, f, x0, rad=arb(10) ** -12):
    x = [arb(v) for v in x0]
    def ev(p):
        F1, F2, neg = f(D(p[0], (1, 0)), D(p[1], (0, 1)))
        return [F1.v, F2.v], [list(F1.d), list(F2.d)], neg
    for _ in range(8):                       # Newton (non-rigorous, midpoints only)
        F, J, _n = ev(x); det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
        x = [(x[0] - (J[1][1] * F[0] - J[0][1] * F[1]) / det).mid(),
             (x[1] - (J[0][0] * F[1] - J[1][0] * F[0]) / det).mid()]
    F, J, _n = ev(x); det = J[0][0] * J[1][1] - J[0][1] * J[1][0]
    C = [[(J[1][1] / det).mid(), (-J[0][1] / det).mid()], [(-J[1][0] / det).mid(), (J[0][0] / det).mid()]]
    X = [x[i] + rad * arb(0, 1) for i in (0, 1)]
    _F, JX, neg = ev(X)
    ok = True
    for i in (0, 1):                         # Krawczyk operator strictly inside the box
        k = -(C[i][0] * F[0] + C[i][1] * F[1])
        for j in (0, 1):
            k += ((1 if i == j else 0) - (C[i][0] * JX[0][j] + C[i][1] * JX[1][j])) * rad * arb(0, 1)
        ok = ok and bool(abs(k) < rad)
    bad = [q for q, v in neg.items() if not bool(v.v < 0)]
    print(name, 'param', x[0].str(18, radius=False), 'R', x[1].str(18, radius=False), 'max margin',
          max(float(v.v.mid()) for v in neg.values()), 'failed:', bad,
          'certified' if ok and not bad else 'NOT CERTIFIED')
    return ok and not bad

if __name__ == '__main__':
    res = [certify('c=2 (n=15, R^4 x R^10)', sys2, (0.795, 0.1892))]
    for c, st in ((3, (0.13, 0.1085)), (4, (0.09, 0.0793)), (6, (0.05, 0.0517))):
        res.append(certify('c=%d (n=%d, R^2 x R^%d)' % (c, 4 * c, 4 * c - 3), sysm(c), st))
    print('ALL CERTIFIED' if all(res) else 'FAILURE')
