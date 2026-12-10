"""SANITY-ONLY (Wave 3.7): end-to-end planar (d = 2) instance of the construction of Sections 4-6 with the
grafting lemma of the Appendix, checked by brute-force lattice-point counting of the final convex polygon.

Starting polygon: a dilated smooth lattice polygon with many smooth vertices (poly2d.smooth_polygon).
Cap packages (i = 0): one graft of the dilated cap M*Q_(+/-) for each nonzero residue M = r mod s, as in
Section 4. Penultimate cut package: for simplicity this test uses the nodes M = r and M = 2p - r
(r = 1..p-1), which makes the degree-0 effect invariant (the only property the triangular solve needs);
it does not use the full moment-matched package of Section 5, and the least period of the degree-1
coefficient is confirmed by brute force instead of by the pivot argument.
Every graft and cut asserts that it is local (the corner neighbourhood is the truncated tangent cone)."""
import sys, time
from fractions import Fraction as Fr
from math import comb, gcd
from qp import count, quasi, least_period, mobius, lcm
from test_caps import cap_rows
from poly2d import hull, clip, rows_of, box_of, prim, det2, smooth_polygon

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def basis_coeffs(f, L):
    """f invariant function on Z/L (depends on gcd(k,L)); return {s: beta_s} with f = sum beta_s 1_{s|k}."""
    F = {g: f[g % L] for g in divisors(L)}
    for g in divisors(L):
        for k in range(L):
            if gcd(k, L) == g:
                assert f[k] == F[g], "not invariant"
    return {s: sum(mobius(s // t) * F[t] for t in divisors(s)) for s in divisors(L)}

def lift(vals, L):
    q = len(vals)
    return [vals[k % q] for k in range(L)]

# ---------- gadgets ----------
def cap_qp(U, p, sign, M, L):
    rows, box, h = cap_rows(2, U, p, sign)
    c = quasi(lambda k: count(rows, box, M * k), 2, p)
    return [lift(c[i], L) for i in range(3)]

def cut_qp(p, M, L):
    def removed(k):
        m = -(-M * k // p) - 1
        return comb(m + 2, 2) if m >= 0 else 0
    c = quasi(removed, 2, p)
    return [[-x for x in lift(c[i], L)] for i in range(3)]

def graft(K, vi, U, p, sign, M):
    v = K[vi]
    ea = prim((K[(vi + 1) % len(K)][0] - v[0], K[(vi + 1) % len(K)][1] - v[1]))
    eb = prim((K[vi - 1][0] - v[0], K[vi - 1][1] - v[1]))
    assert det2(ea, eb) == 1, "starting vertex not smooth"
    c1, c2 = (1, -2), (1, -1)                  # in the cap's strict cone; det = 1
    # B = E C^{-1}, C^{-1} = [[-1,-1],[2,1]]
    Ci = [[-1, -1], [2, 1]]
    E = [[ea[0], eb[0]], [ea[1], eb[1]]]
    B = [[sum(E[r][t] * Ci[t][c] for t in range(2)) for c in range(2)] for r in range(2)]
    detB = B[0][0] * B[1][1] - B[0][1] * B[1][0]
    assert abs(detB) == 1
    Binv = [[B[1][1] * detB, -B[0][1] * detB], [-B[1][0] * detB, B[0][0] * detB]]
    rows, box, h = cap_rows(2, U, p, sign)
    rows = [(a, M * b) for a, b in rows]
    verts = [(Fr(0), Fr(0)), (Fr(M * U), Fr(0)), (Fr(0), M * h)]
    N0 = 3 * M * U + 1
    t = (N0 * (ea[0] + eb[0]), N0 * (ea[1] + eb[1]))
    Bx = lambda x: (B[0][0] * x[0] + B[0][1] * x[1], B[1][0] * x[0] + B[1][1] * x[1])
    Qv = [(Bx(x)[0] + t[0], Bx(x)[1] + t[1]) for x in verts]
    nprime = (-Binv[1][0], -Binv[1][1])      # n'(z) = -(B^{-1} z)_y
    n = lambda z: nprime[0] * z[0] + nprime[1] * z[1]
    assert n(ea) == 2 and n(eb) == 1
    # nonbase rows of Q' (cap rows 0 and 2; row 1 is the base y>=0)
    nb = []
    for idx, (a, b) in enumerate(rows):
        if idx == 1:
            continue
        aB = (a[0] * Binv[0][0] + a[1] * Binv[1][0], a[0] * Binv[0][1] + a[1] * Binv[1][1])
        nb.append((aB, b + aB[0] * t[0] + aB[1] * t[1]))
    for (a, b) in nb:
        assert a[0] * ea[0] + a[1] * ea[1] < 0 and a[0] * eb[0] + a[1] * eb[1] < 0, "D not in strict cone"
    H = n(t) + 1
    while True:
        if H % 2 == 0:
            tips = [(Fr(H, 2) * ea[0], Fr(H, 2) * ea[1]), (H * eb[0], H * eb[1])]
            if all(a[0] * z[0] + a[1] * z[1] <= b for a, b in nb for z in tips):
                break
        H += 1
    # global coordinates
    G = lambda z: (v[0] + z[0], v[1] + z[1])
    nv = n(v)
    tip = clip(K, nprime, H + nv)
    expect = hull([v, G(tips[0]), G(tips[1])])
    assert sorted(tip) == sorted(expect), "corner neighbourhood not local; enlarge T"
    Pplus = clip(K, (-nprime[0], -nprime[1]), -H - nv)
    Knew = hull(Pplus + [G(z) for z in Qv])
    return Knew

def cut(K, vi, p, M):
    v = K[vi]
    ea = prim((K[(vi + 1) % len(K)][0] - v[0], K[(vi + 1) % len(K)][1] - v[1]))
    eb = prim((K[vi - 1][0] - v[0], K[vi - 1][1] - v[1]))
    assert det2(ea, eb) == 1
    # u = E^{-1}(z-v); E^{-1} = [[eb1,-eb0],[-ea1,ea0]]
    s = (eb[1] - ea[1], -eb[0] + ea[0])       # (1,1) E^{-1}
    a = (-s[0], -s[1]); b = -Fr(M, p) - (s[0] * v[0] + s[1] * v[1])
    Knew = clip(K, a, b)
    assert len(Knew) == len(K) + 1 and all(w in Knew for w in K if w != v), "cut not local"
    return Knew

# ---------- the triangular solve of Section 6 (d = 2) ----------
def plan(p0, p1, L, U):
    ops = []      # (kind, params, contribution)
    total = [[Fr(0)] * L for _ in range(3)]
    def add(contrib, mult):
        for i in range(3):
            for k in range(L):
                total[i][k] += mult * contrib[i][k]
    # penultimate cuts: residues r=1..p1-1, nodes M=r and M=2p1-r (equal moments of degree 0,1)
    if p1 > 1:
        for r in range(1, p1):
            for M in (r, 2 * p1 - r):
                c = cut_qp(p1, M, L); ops.append(("cut", (p1, M), c, 1)); add(c, 1)
    # cap packages (i = 0): one node per nonzero residue, M_r = r
    packs = {}
    for s in divisors(L):
        if s == 1:
            continue
        for sign in (1, -1):
            con = [[Fr(0)] * L for _ in range(3)]
            for r in range(1, s):
                c = cap_qp(U, s, sign, r, L)
                for i in range(3):
                    for k in range(L):
                        con[i][k] += c[i][k]
            packs[(s, sign)] = con
    lam = {}
    for s in sorted(divisors(L), reverse=True):
        if s == 1:
            continue
        cur = basis_coeffs([x - total[0][0] for x in total[0]], L)[s]
        target = Fr(1) if s == p0 else Fr(0)
        if cur == target:
            continue
        for sign in (1, -1):
            piv = basis_coeffs(packs[(s, sign)][0], L)[s]
            if piv != 0 and (target - cur) / piv > 0:
                lam[(s, sign)] = (target - cur) / piv
                add(packs[(s, sign)], lam[(s, sign)])
                break
        else:
            raise RuntimeError("no sign-appropriate package")
    den = lcm(*[x.denominator for x in lam.values()])
    return ops, lam, den

def run(p0, p1, U=3, T=None, level=3):
    L = lcm(p0, p1)
    ops, lam, den = plan(p0, p1, L, U)
    nops = den * len(ops) + sum(int(x * den) * (s - 1) for (s, sign), x in lam.items())
    print(f"target (p0,p1,p2)=({p0},{p1},1): cuts={len(ops)}x{den}, cap packages {dict((k, str(v)) for k, v in lam.items())} x{den}; local operations: {nops}")
    while True:
        K = smooth_polygon(level, 1)
        if len(K) >= nops:
            break
        level += 1
    if T is None:
        T = 40 * (U + 1) * L
    K = smooth_polygon(level, T)
    order = list(range(len(K)))
    vertices = [K[i] for i in order]
    used = 0
    def idx(K, v):
        return K.index(v)
    predicted = [[Fr(0)] * L for _ in range(3)]
    def add(c, m):
        for i in range(3):
            for k in range(L):
                predicted[i][k] += m * c[i][k]
    for (_, (p, M), c, _) in ops:
        for _ in range(den):
            K = cut(K, idx(K, vertices[used]), p, M); used += 1
            add(c, 1)
    for (s, sign), x in lam.items():
        for _ in range(int(x * den)):
            for r in range(1, s):
                K = graft(K, idx(K, vertices[used]), U, s, sign, r); used += 1
                add(cap_qp(U, s, sign, r, L), 1)
    rows, box = rows_of(K), box_of(K)
    t0 = time.time()
    c = quasi(lambda k: count(rows, box, k), 2, L)
    per = [least_period(c[i]) for i in range(3)]
    modc = lambda v: [x - v[0] for x in v]
    agree = all(modc(c[i]) == modc(predicted[i]) for i in range(3))
    ok = per == [p0, p1, 1]
    print(f"   final convex polygon: {len(K)} vertices, coordinates up to {float(max(abs(x) for z in K for x in z)):.0f}; "
          f"brute-force period sequence {tuple(per)} (target {(p0, p1, 1)}): {'OK' if ok else 'FAIL'}; "
          f"agrees with sum of local contributions: {agree}  [{time.time()-t0:.1f}s]")
    return ok and agree

if __name__ == "__main__":
    targets = [(2, 1), (1, 2), (3, 2), (4, 2), (2, 4), (6, 1)]
    if len(sys.argv) > 1:
        targets = [tuple(map(int, a.split(','))) for a in sys.argv[1:]]
    allok = True
    for p0, p1 in targets:
        allok &= run(p0, p1)
    print("ALL PLANAR TARGETS REALIZED" if allok else "FAILURE")
