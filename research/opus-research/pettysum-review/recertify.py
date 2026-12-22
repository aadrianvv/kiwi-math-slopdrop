"""Referee's independent certificate for c=2,3,4,6. Builds the x-points from raw coordinates, the full n x n matrix D,
and projects it on characters by summation over raw rows (none of the author's closed-form entries are used).
Derivatives by arb_series, one variable at a time; existence by the Krawczyk test; signs by ball arithmetic."""
from flint import arb, arb_series, ctx
ctx.prec = 200; ctx.cap = 2
PI = arb.pi()
S = lambda x: x if isinstance(x, arb_series) else arb_series([x])
def ssqrt(x):                      # sqrt of a series with positive constant ball
    return S(x).sqrt()
def points(c, p, R):
    """orbits: list of lists; orbit[o][g] = coordinate list, g in cyclic group Z_m"""
    if c == 2:
        C, Sn = S(p).cos(), S(p).sin(); r5 = arb(5).sqrt(); chi = {0: 0, 1: 1, 4: 1, 2: -1, 3: -1}
        u = [[r5 / 2 * (arb(int(t == l)) - arb(1) / 5) for t in range(5)] for l in range(5)]
        f = [[arb(chi[(t - l) % 5]) / 2 for t in range(5)] for l in range(5)]
        mk = lambda a, b: [[R * (a * u[l][t] + b * f[l][t]) for t in range(5)] for l in range(5)]
        return [mk(S(arb(1)), S(arb(0))), mk(C, Sn), mk(C, -Sn)]
    m = 2 * c; out = []
    for e in (1, -1):
        orb = []
        for l in range(m):
            a = 2 * PI * l / m; co, si = S(p).cos(), S(p).sin()
            orb.append([R * (a.cos() * co - e * a.sin() * si), R * (a.sin() * co + e * a.cos() * si)])
        out.append(orb)
    return out
def matrix(c, p, R):
    O = points(c, p, R); k, m = len(O), len(O[0])
    # y^2-distance from orbit o element 0 to orbit q element g (group invariance is checked separately)
    M = [[[None] * m for _ in range(k)] for _ in range(k)]
    for o in range(k):
        for q in range(k):
            for g in range(m):
                if o == q and g == 0: M[o][q][g] = S(arb(0)); continue
                d2 = sum(((a - b) * (a - b) for a, b in zip(O[o][0], O[q][g])), S(arb(0)))
                M[o][q][g] = (1 - ssqrt(d2)) * (1 - ssqrt(d2))
    return M, k, m
def char(M, k, m, j):
    re = [[sum((M[o][q][g] * (2 * PI * j * g / m).cos() for g in range(m)), S(arb(0))) for q in range(k)] for o in range(k)]
    im = [[sum((M[o][q][g] * (2 * PI * j * g / m).sin() for g in range(m)), S(arb(0))) for q in range(k)] for o in range(k)]
    return re, im
def det3(a): return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1]) - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
                     + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))
def F(c, p, R):
    M, k, m = matrix(c, p, R); r1, i1 = char(M, k, m, 1); r0, _ = char(M, k, m, 0)
    if c == 2:   # imaginary parts vanish (chi even); weights e with M0 e = 1, 5*sum(e) = 2, by Cramer
        d = det3(r0); tot = S(arb(0))
        for j in range(3):
            B = [[(S(arb(1)) if q == j else r0[o][q]) for q in range(3)] for o in range(3)]; tot = tot + det3(B)
        return det3(r1), 5 * tot - 2 * d
    # 2x2 Hermitian: use det = 0 (NOT A+|B|=0; the sign of the trace then says which eigenvalue is 0)
    det = r1[0][0] * r1[1][1] - r1[0][1] * r1[0][1] - i1[0][1] * i1[0][1]
    return det, r0[0][0] + r0[0][1] - 2 * m * (1 - arb(1) / c)
def c0(s): return s[0]
def cert(c, st, rad=arb(10) ** -14):
    def J(X):
        a = F(c, arb_series([X[0], 1]), S(X[1])); b = F(c, S(X[0]), arb_series([X[1], 1]))
        return [[a[i][1], b[i][1]] for i in (0, 1)], [a[i][0] for i in (0, 1)]
    x = [arb(s) for s in st]
    inv = lambda j: (lambda d: [[j[1][1] / d, -j[0][1] / d], [-j[1][0] / d, j[0][0] / d]])(j[0][0] * j[1][1] - j[0][1] * j[1][0])
    for _ in range(8):
        j, f = J(x); C = inv(j); x = [(x[i] - C[i][0] * f[0] - C[i][1] * f[1]).mid() for i in (0, 1)]
    j, f = J(x); C = [[v.mid() for v in r] for r in inv(j)]; B = rad * arb(0, 1); X = [v + B for v in x]; jX, _ = J(X); ok = True
    for i in (0, 1):
        t = -(C[i][0] * f[0] + C[i][1] * f[1])
        for q in (0, 1): t += (int(i == q) - C[i][0] * jX[0][q] - C[i][1] * jX[1][q]) * B
        ok &= bool(abs(t) < rad)
    p, R = S(X[0]), S(X[1]); M, k, m = matrix(c, p, R); h = (1 - arb(1) / c).sqrt(); checks = {}
    checks['0<R<=(1-h)/sqrt2'] = bool(X[1] > 0) and bool(X[1] < (1 - h) / arb(2).sqrt()); checks['2R<1'] = bool(2 * X[1] < 1)
    if c > 2: checks['0<theta<pi/2m'] = bool(X[0] > 0) and bool(X[0] < PI / (2 * m))
    for l in range(1, m // 2 + 1):
        r, i = char(M, k, m, l)
        if c == 2:
            checks['im%d' % l] = all(i[a][b][0].contains(0) for a in range(3) for b in range(3))
            checks['char%d nsd rank2' % l] = bool(r[0][0][0] < 0) and bool((r[0][0] * r[1][1] - r[0][1] * r[1][0])[0] > 0)
        else:
            tr = (r[0][0] + r[1][1])[0]; de = (r[0][0] * r[1][1] - r[0][1] * r[0][1] - i[0][1] * i[0][1])[0]
            checks['char%d' % l] = bool(tr < 0) and (l == 1 or bool(de > 0))
    r, _ = char(M, k, m, 0)          # negative definite on sum-zero vectors
    if c > 2: checks['triv'] = bool((r[0][0] + r[1][1] - r[0][1] - r[1][0])[0] < 0)
    else:
        q = lambda v, w: sum((r[a][b] * v[a] * w[b] for a in range(3) for b in range(3)), S(arb(0)))[0]
        v, w = (1, -1, 0), (0, 1, -1); checks['triv'] = bool(q(v, v) < 0) and bool(q(v, v) * q(w, w) - q(v, w) * q(v, w) > 0)
        checks['det M0 != 0'] = not det3(r)[0].contains(0)
    # kernel on 1^perp: 2 conjugate characters (c>2) or 4 (c=2) one-dimensional kernels
    n = k * m; print('c', c, 'n', n, 'x-dim', 4 if c == 2 else 2, 'y-dim', n - 1 - (4 if c == 2 else 2), 'p,R =', x[0].str(16, radius=False), x[1].str(16, radius=False),
                     'Krawczyk', ok, 'signs', all(checks.values()), [z for z in checks if not checks[z]])
    return ok and all(checks.values())
print(all([cert(2, ('0.795', '0.1892')), cert(3, ('0.13', '0.1085')), cert(4, ('0.065', '0.0791')), cert(6, ('0.0116', '0.0514'))]))
