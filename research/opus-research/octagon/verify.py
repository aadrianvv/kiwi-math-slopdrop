#!/usr/bin/env python3
"""Exact check (standard library only) that a symmetric 18-gon contains no vertices of an affine-regular octagon.

All numbers are p + q*sqrt(2) with integers p, q, stored as pairs (p, q).  No floating point is used.
The centre of the octagon is NOT assumed to be the centre of symmetry.
Usage: python3 -S verify.py          (one to two minutes)
       python3 -S verify.py --test   (also runs the same code on polygons that do have octagons)
"""
import sys
from itertools import product, combinations

def need(cond, msg=''):
    if not cond: raise SystemExit('CHECK FAILED: '+str(msg))

# ---------- arithmetic in Z[sqrt 2] ----------
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def sub(a, b): return (a[0]-b[0], a[1]-b[1])
def neg(a): return (-a[0], -a[1])
def mul(a, b): return (a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def sgn(a):
    p, q = a
    if p >= 0 and q >= 0: return 1 if (p or q) else 0
    if p <= 0 and q <= 0: return -1
    t = p*p-2*q*q                       # nonzero, since sqrt 2 is irrational
    return (1 if t > 0 else -1) if p > 0 else (1 if t < 0 else -1)
def le(a, b): return sgn(sub(a, b)) <= 0
def I(n): return (n, 0)
ZERO, ONE = (0, 0), (1, 0)
def cross(u, v): return sub(mul(u[0], v[1]), mul(u[1], v[0]))
def vsub(u, v): return (sub(u[0], v[0]), sub(u[1], v[1]))

# ---------- the octagon: p_j = c_{j0} p_0 + c_{j1} p_1 + c_{j2} p_2 ----------
def coefficients():
    c = [[ONE, ZERO, ZERO], [ZERO, ONE, ZERO], [ZERO, ZERO, ONE]]
    lam = (1, 1)                        # p_{j+3} - p_j = (1+sqrt 2)(p_{j+2} - p_{j+1})
    for j in range(3, 11):
        c.append([add(c[j-3][i], mul(lam, sub(c[j-1][i], c[j-2][i]))) for i in range(3)])
    need(c[8:11] == c[0:3])             # the recursion closes up after eight steps
    for r in c: need(add(add(r[0], r[1]), r[2]) == ONE)
    return c[:8]
C = coefficients()

def polygon(half):
    V = [(x if isinstance(x, tuple) else I(x), y if isinstance(y, tuple) else I(y)) for x, y in half]
    return V + [(neg(x), neg(y)) for x, y in V]

def check_simple(V):
    """Simple closed polygon; no vertical edge; no two edges on a common line."""
    m = len(V)
    E = [(V[i], V[(i+1) % m]) for i in range(m)]
    for i in range(m):
        need(sgn(sub(E[i][0][0], E[i][1][0])) != 0, "vertical edge")
        for j in range(i+1, m):
            a, b = E[i]; c, d = E[j]
            o = [sgn(cross(vsub(b, a), vsub(c, a))), sgn(cross(vsub(b, a), vsub(d, a))),
                 sgn(cross(vsub(d, c), vsub(a, c))), sgn(cross(vsub(d, c), vsub(b, c)))]
            need(o[0] or o[1], "two edges on one line")
            if j == i+1 or (i == 0 and j == m-1): continue          # adjacent: lines differ, so only the shared vertex
            need(o[0]*o[1] > 0 or o[2]*o[3] > 0, ("edges meet", i, j))

def det3(M):
    a, b, c = M
    return add(sub(mul(a[0], sub(mul(b[1], c[2]), mul(b[2], c[1]))),
                   mul(a[1], sub(mul(b[0], c[2]), mul(b[2], c[0])))),
               mul(a[2], sub(mul(b[0], c[1]), mul(b[1], c[0]))))

def cramer(R, d):
    """R: three rows (a0,a1,a2,r).  Returns numerators over |d|, and |d|."""
    out = []
    for k in range(3):
        out.append(det3([[row[3] if i == k else row[i] for i in range(3)] for row in R]))
    if sgn(d) < 0: return [neg(x) for x in out], neg(d)
    return out, d

def search(V):
    """Exhaustive search.  Returns statistics, collinear solutions, genuine octagons, unresolved singular systems."""
    m = len(V); h = m//2
    A = V; B = [V[(i+1) % m] for i in range(m)]; D = [vsub(B[i], A[i]) for i in range(m)]
    NA = [[cross(D[f], A[e]) for e in range(m)] for f in range(m)]
    NB = [[cross(D[f], B[e]) for e in range(m)] for f in range(m)]
    ND = [[sub(NB[f][e], NA[f][e]) for e in range(m)] for f in range(m)]
    def mm(a, b): return (a, b) if le(a, b) else (b, a)
    # value ranges of c*L over edge e for each functional L in {x, y, normal of f}, each coefficient of each p_j
    def tab(FA, FB):
        return [[[mm(mul(C[j][i], FA[e]), mul(C[j][i], FB[e])) for e in range(m)] for i in range(3)] for j in range(8)]
    TX = tab([a[0] for a in A], [b[0] for b in B]); TY = tab([a[1] for a in A], [b[1] for b in B])
    TN = [tab(NA[f], NB[f]) for f in range(m)]
    BX = [mm(A[e][0], B[e][0]) for e in range(m)]; BY = [mm(A[e][1], B[e][1]) for e in range(m)]
    def rg(T, j, e):
        a, b, c = T[j][0][e[0]], T[j][1][e[1]], T[j][2][e[2]]
        return add(add(a[0], b[0]), c[0]), add(add(a[1], b[1]), c[1])
    stat = dict(triples=0, triples_left=0, systems=0, regular=0, singular=0)
    genuine, collinear, unresolved = {}, {}, []

    def row(j, f, e):
        """equation 'p_j lies on the line of edge f' in the edge parameters s0,s1,s2 of p0,p1,p2"""
        r = NA[f][f]; a = []
        for i in range(3):
            a.append(mul(C[j][i], ND[f][e[i]])); r = sub(r, mul(C[j][i], NA[f][e[i]]))
        return (a[0], a[1], a[2], r)

    def handle(e, num, d):
        """num/d are the parameters.  Check that all eight points are on the curve, then classify."""
        for x in num:
            if sgn(x) < 0 or not le(x, d): return
        P = [(add(mul(A[e[i]][0], d), mul(D[e[i]][0], num[i])), add(mul(A[e[i]][1], d), mul(D[e[i]][1], num[i])))
             for i in range(3)]
        Q = []
        for j in range(8):
            x = y = ZERO
            for i in range(3):
                x = add(x, mul(C[j][i], P[i][0])); y = add(y, mul(C[j][i], P[i][1]))
            Q.append((x, y))
        for (x, y) in Q[3:]:
            for f in range(m):
                if sgn(sub(cross(D[f], (x, y)), mul(NA[f][f], d))) == 0 and \
                   le(mul(BX[f][0], d), x) and le(x, mul(BX[f][1], d)): break
            else: return
        area = cross(vsub(P[1], P[0]), vsub(P[2], P[0]))
        s = 2**0.5; fl = lambda z: z[0]+z[1]*s                 # floats only for printing and grouping labels
        key = tuple((round(fl(x)/fl(d), 6), round(fl(y)/fl(d), 6)) for x, y in Q)
        (genuine if sgn(area) else collinear)[key] = tuple(e)

    for e in product(range(h), range(m), range(m)):            # p0 on the first half, by central symmetry
        if e[0] == e[1] == e[2]: continue                      # three vertices on one line: impossible
        stat['triples'] += 1
        L = []
        for j in range(3, 8):
            x0, x1 = rg(TX, j, e); y0, y1 = rg(TY, j, e); l = []
            for f in range(m):
                if not (le(x0, BX[f][1]) and le(BX[f][0], x1) and le(y0, BY[f][1]) and le(BY[f][0], y1)): continue
                n0, n1 = rg(TN[f], j, e)
                if le(n0, NA[f][f]) and le(NA[f][f], n1): l.append(f)
            if not l: break
            L.append(l)
        if len(L) < 5: continue
        stat['triples_left'] += 1
        R = [{f: row(j+3, f, e) for f in L[j]} for j in range(5)]
        for f3, f4, f5 in product(*L[:3]):
            w = e+(f3, f4, f5)
            if any(w.count(f) > 2 for f in w): continue        # three vertices on one line: impossible
            stat['systems'] += 1
            M = [R[0][f3], R[1][f4], R[2][f5]]; d = det3(M)
            if sgn(d):
                stat['regular'] += 1; handle(e, *cramer(M, d)); continue
            stat['singular'] += 1
            for f6, f7 in product(L[3], L[4]):
                w2 = w+(f6, f7)
                if any(w2.count(f) > 2 for f in w2): continue
                MM = M+[R[3][f6], R[4][f7]]
                for T in combinations(MM, 3):
                    d = det3(T)
                    if sgn(d): handle(e, *cramer(T, d)); break
                else: unresolved.append((w2, MM))
    return stat, collinear, genuine, unresolved

def solvable(MM):
    """Rank test: is the (singular) linear system MM consistent?  Fraction-free elimination."""
    M = [list(r) for r in MM]; r = 0
    for c in range(3):
        p = next((i for i in range(r, len(M)) if sgn(M[i][c])), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r+1, len(M)):
            a, b = M[r][c], M[i][c]
            M[i] = [sub(mul(a, M[i][k]), mul(b, M[r][k])) for k in range(4)]
        r += 1
    return all(sgn(row[3]) == 0 for row in M[r:]), r

HALF = [(41, -10), ((-88, 100), 0), (60, -12), (84, -8), (102, 1), (60, -2), (47, 15), ((-100, 88), 0), (11, 23)]

def report(V, name):
    check_simple(V); print(name, ": simple closed polygon with", len(V), "edges")
    stat, col, gen, unr = search(V)
    print("  ", stat)
    cons = [(w, solvable(M)[1]) for w, M in unr if solvable(M)[0]]
    print("   singular systems of all five equations:", len(unr), " of which consistent:", len(cons), cons[:10])
    pts = {frozenset(k) for k in col}
    print("   labelled solutions of zero area:", len(col), " as point sets:", len(pts))
    print("      sizes of these sets:", {k: sum(len(s) == k for s in pts) for k in sorted({len(s) for s in pts})})
    for s in pts:
        if len(s) == 8: print("      eight distinct collinear points:", sorted(s))
    print("   labelled genuine octagons:", len(gen), " as point sets:", len({frozenset(k) for k in gen}))
    return len(gen), len(cons)

if __name__ == "__main__":
    V = polygon(HALF)
    g, c = report(V, "18-gon")
    print("PASS: no genuine affine-regular octagon" if g == 0 and c == 0 else "NOT PROVED")
    if "--test" in sys.argv:
        # control 1: shift one vertex; control 2: an irregular convex symmetric octagon; both must contain octagons
        for nm, H in (("control 1", HALF[:1]+[((-89, 100), 1)]+HALF[2:]), ("control 1'", HALF[:1]+[((-88, 100), -1)]+HALF[2:]),
                      ("control 2", [(10, 1), (8, 7), (2, 11), (-7, 6)])):
            g, _ = report(polygon(H), nm); print("OK, octagon found" if g else "CONTROL FAILED")
