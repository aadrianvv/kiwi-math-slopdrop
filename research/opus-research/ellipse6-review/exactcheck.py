#!/usr/bin/env python3
"""Independent exact check of the six-point certificate.

usage: exactcheck.py CERT OUT [start stop]      (lines start..stop-1, 0-based)

Every nonblank line has 25 integers (c0..c4 for f_1..f_5; f_0 = 0); a leading
bit mask (26 numbers) is allowed and is only reported, never trusted.

For each line, with t = tan(theta/2) in R u {infinity}:
 * (1+t^2)^2 (f_i-f_j) is an integer quartic p_ij.  All 15 are factored over Z.
 * Real roots of the distinct irreducible factors are isolated (certified balls,
   each confirmed by a sign change, the number confirmed by Sturm's theorem),
   refined until pairwise disjoint; t = infinity is a crossing iff deg p_ij < 4.
 * Between consecutive crossings the six integer values at a rational point are
   compared exactly: this gives one strict linear order per arc.
 * psi(A) = {x: f_x <= max_A f}: its closed sets are the intersections of the
   prefixes of these orders (and the empty set, by convention).
 * Strictness: at a crossing r, p_ij(r)=0 iff the factor of r divides p_ij;
   other signs are those of an adjacent arc.  For every x, the set
   G = {j: f_j(r) > f_x(r)} must contain {j: f_j > f_x} for some arc.  Hence every
   x in psi(A)\\A has max_A f - f_x > 0 on the WHOLE circle.
Any doubt => the line is rejected.  Output: mask per good line, 'BAD reason' else.
The mask has bit S set iff the subset S of {0..5} (as a 6-bit number) is closed.
"""
import sys
from fractions import Fraction
from math import gcd
from flint import fmpz_poly, ctx

PAIRS = [(i, j) for i in range(6) for j in range(i)]
FULL = 63

class Bad(Exception):
    pass

def quartic(c):
    c0, c1, c2, c3, c4 = c
    # (1+t^2)^2 * f, cos = (1-t^2)/(1+t^2), sin = 2t/(1+t^2),
    # cos2 = (1-6t^2+t^4)/(1+t^2)^2, sin2 = 4t(1-t^2)/(1+t^2)^2
    return [c0 + c1 + c3, 2*c2 + 4*c4, 2*c0 - 6*c3, 2*c2 - 4*c4, c0 - c1 + c3]

def dyadic(x):
    """exact Fraction of an exact arb"""
    m, e = x.man_exp()
    m, e = int(m), int(e)
    return Fraction(m << e) if e >= 0 else Fraction(m, 1 << -e)

def real_roots(facs):
    """facs: list of distinct irreducible polys. Sorted [(lo, hi, idx)], disjoint."""
    prec = 64
    while prec <= 4096:
        ctx.prec = prec
        out = []
        for k, p in enumerate(facs):
            if p.degree() == 1:
                r = Fraction(-int(p[0]), int(p[1]))
                out.append((r, r, k))
                continue
            before = len(out)
            for z, _ in p.complex_roots():
                if z.imag == 0:             # exact zero: certified real
                    lo, hi = dyadic(z.real.lower()), dyadic(z.real.upper())
                    # own certificate: sign change on [lo,hi]
                    if evs(p, lo) * evs(p, hi) >= 0:
                        raise Bad('root bracket')
                    out.append((lo, hi, k))
                elif z.imag.contains(0):
                    raise Bad('undecided real root')
            if len(out) - before != sturm_count(p):
                raise Bad('real root count disagrees with Sturm')
        out.sort()
        if all(out[i][1] < out[i+1][0] for i in range(len(out)-1)):
            return out
        prec *= 2
    raise Bad('roots not separated')

def sturm_count(p):
    """number of distinct real roots of a squarefree integer polynomial, by
    Sturm's theorem in plain Python integers (no library root finder)"""
    f = [int(x) for x in p.coeffs()][::-1]      # leading coefficient first
    n = len(f) - 1
    seq = [f, [c*(n-i) for i, c in enumerate(f[:-1])]]
    while len(seq[-1]) > 1:
        a, b = list(seq[-2]), seq[-1]
        m = b[0]*b[0]                           # positive multiplier
        while len(a) >= len(b):
            c = a[0]*b[0]
            a = [x*m for x in a]
            for i, y in enumerate(b):
                a[i] -= c*y
            a = a[1:]
        while a and a[0] == 0:
            a = a[1:]
        if not a:
            raise Bad('not squarefree')
        g = 0
        for x in a:
            g = gcd(g, x)
        seq.append([-x//g for x in a])
    pos = [r[0] > 0 for r in seq]
    neg = [(r[0] > 0) ^ ((len(r)-1) & 1) for r in seq]
    var = lambda v: sum(v[i] != v[i+1] for i in range(len(v)-1))
    return var(neg) - var(pos)

def evs(p, q):
    a, b, d = q.numerator, q.denominator, p.degree()
    s = 0
    for i in range(d, -1, -1):
        s = s*a + int(p[i]) * b**(d-i)
    return (s > 0) - (s < 0)

def simplest(a, b):
    """rational with small denominator strictly inside (a,b), a<b"""
    m = (a+b)/2
    d = 1
    while True:
        r = Fraction(round(m*d), d)
        if a < r < b:
            return r
        d *= 2

def analyse(cs):
    q = [quartic(c) for c in cs]
    facs, index, vanish = [], {}, []        # vanish[k] = set of pairs with factor k
    inf = []
    for (i, j) in PAIRS:
        d = [x-y for x, y in zip(q[i], q[j])]
        if not any(d):
            raise Bad('identical functions')
        if d[4] == 0:
            inf.append((i, j))
        for p, _ in fmpz_poly(d).factor()[1]:
            if p.leading_coefficient() < 0:
                p = -p
            key = tuple(int(x) for x in p.coeffs())
            if key not in index:
                index[key] = len(facs)
                facs.append(p)
                vanish.append([])
            vanish[index[key]].append((i, j))
    roots = real_roots(facs)
    # sample points: one in each arc of the projective line
    if roots:
        pts = [Fraction(roots[0][0].__floor__() - 1)]
        pts += [simplest(roots[i][1], roots[i+1][0]) for i in range(len(roots)-1)]
        pts.append(Fraction(roots[-1][1].__ceil__() + 1))
    else:
        pts = [Fraction(0)]
    arcs = []                               # above[x] = {j: f_j > f_x} per arc
    family = {0, FULL}
    for r in pts:
        a, b = r.numerator, r.denominator
        v = []
        for c in q:
            v.append(c[0]*b**4 + a*(c[1]*b**3 + a*(c[2]*b*b + a*(c[3]*b + a*c[4]))))
        if len(set(v)) != 6:
            raise Bad('tie at sample point')
        o = sorted(range(6), key=v.__getitem__)
        s, ab = 0, [0]*6
        for x in o:
            s |= 1 << x
            family.add(s)
            ab[x] = FULL ^ s
        arcs.append(ab)
    # crossings: (pairs tied there, an adjacent arc)
    cross = [(vanish[k], arcs[n]) for n, (_, _, k) in enumerate(roots)]
    if inf:
        cross.append((inf, arcs[0]))
    mins = [set(a[x] for a in arcs) for x in range(6)]
    for tied, ab in cross:
        g = list(ab)
        for i, j in tied:
            g[i] &= ~(1 << j)
            g[j] &= ~(1 << i)
        for x in range(6):
            if g[x] not in mins[x] and not any(m & ~g[x] == 0 for m in mins[x]):
                raise Bad('non-strict at a crossing')
    fam = set(family)
    new = list(fam)
    while new:
        s = new.pop()
        for u in list(fam):
            w = s & u
            if w not in fam:
                fam.add(w)
                new.append(w)
    # convex geometry axioms, checked explicitly
    for s in fam:
        if s != FULL and not any((s | 1 << x) in fam for x in range(6) if not s >> x & 1):
            raise Bad('no extension')
        for u in fam:
            if s & u not in fam:
                raise Bad('not intersection closed')
    m = 0
    for s in fam:
        m |= 1 << s
    return m

def parse(line):
    v = [int(x) for x in line.split()]
    mask = None
    if len(v) == 26:
        mask, v = v[0], v[1:]
    if len(v) != 25:
        raise Bad('wrong number of integers')
    return mask, [[0]*5] + [v[5*i:5*i+5] for i in range(5)]

def main():
    cert, out = sys.argv[1:3]
    lo, hi = (int(sys.argv[3]), int(sys.argv[4])) if len(sys.argv) > 4 else (0, 10**9)
    good = bad = 0
    with open(cert) as f, open(out, 'w') as g:
        for n, line in enumerate(f):
            if n < lo or not line.strip():
                continue
            if n >= hi:
                break
            try:
                stated, cs = parse(line)
                m = analyse(cs)
                good += 1
                g.write('%d %d %s\n' % (n, m, '-' if stated is None else stated))
            except (Bad, ValueError) as e:
                bad += 1
                g.write('%d BAD %s\n' % (n, e))
    print('lines %d..%d: good %d, bad %d' % (lo, hi, good, bad))

if __name__ == '__main__':
    main()
