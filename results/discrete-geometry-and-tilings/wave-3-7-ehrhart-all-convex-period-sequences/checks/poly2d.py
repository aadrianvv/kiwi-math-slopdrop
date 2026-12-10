"""Exact 2D polygon toolkit for the Wave 3.7 end-to-end check."""
from fractions import Fraction as Fr
from math import gcd


def cross(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def hull(pts):
    pts = sorted(set((Fr(x), Fr(y)) for x, y in pts))
    if len(pts) <= 2:
        return pts
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0:
            lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0:
            up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]  # CCW, no collinear points


def clip(poly, a, b):
    """poly CCW; keep a.z <= b."""
    out = []
    n = len(poly)
    f = lambda z: a[0] * z[0] + a[1] * z[1] - b
    for i in range(n):
        P, Q = poly[i], poly[(i + 1) % n]
        fp, fq = f(P), f(Q)
        if fp <= 0:
            out.append(P)
        if (fp < 0 < fq) or (fq < 0 < fp):
            t = fp / (fp - fq)
            out.append((P[0] + t * (Q[0] - P[0]), P[1] + t * (Q[1] - P[1])))
    return hull(out)


def rows_of(poly):
    rows = []
    n = len(poly)
    for i in range(n):
        P, Q = poly[i], poly[(i + 1) % n]
        ex, ey = Q[0] - P[0], Q[1] - P[1]
        rows.append(([ey, -ex], ey * P[0] - ex * P[1]))
    return rows


def box_of(poly):
    xs = [p[0] for p in poly]; ys = [p[1] for p in poly]
    return [(min(xs), max(xs)), (min(ys), max(ys))]


def prim(v):
    x, y = Fr(v[0]), Fr(v[1])
    m = x.denominator * y.denominator // gcd(x.denominator, y.denominator)
    xi, yi = int(x * m), int(y * m)
    g = gcd(xi, yi)
    return (xi // g, yi // g)


def det2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def smooth_polygon(level, T):
    """Lattice polygon whose edge directions are a Stern-Brocot/Farey sequence in each quadrant
    (consecutive directions have determinant 1), each edge of length T * (primitive vector)."""
    q = [(1, 0), (0, 1)]
    for _ in range(level):
        new = [q[0]]
        for a, b in zip(q, q[1:]):
            new += [(a[0] + b[0], a[1] + b[1]), b]
        q = new
    dirs = []
    for rot in range(4):
        for v in q[:-1]:
            x, y = v
            for _ in range(rot):
                x, y = -y, x
            dirs.append((x, y))
    pts = [(Fr(0), Fr(0))]
    for v in dirs[:-1]:
        pts.append((pts[-1][0] + T * v[0], pts[-1][1] + T * v[1]))
    P = hull(pts)
    assert len(P) == len(dirs)
    return P
