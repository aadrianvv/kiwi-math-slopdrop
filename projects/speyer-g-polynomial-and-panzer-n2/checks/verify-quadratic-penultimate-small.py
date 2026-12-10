#!/usr/bin/env python3
"""SANITY-ONLY replay for proofs/quadratic.md and proofs/penultimate.md (verification campaign, 2026-12).

Independent implementation (standard library only):
  * enumerates all non-isomorphic matroids on <= NMAX elements by single-element extensions
    (modular cuts <-> linear subclasses of hyperplanes) and checks the counts 1,2,4,8,17,38,98,306,1724;
  * computes Speyer's g-polynomial by torus localization on the permutahedral fan from the formula of
    Berget-Eur-Spink-Tseng Thm 10.12 as written in Fink-Shaw-Speyer v2 (arXiv:2411.19521v2), proof of Thm 3.8:
        g_i(M) = (-1)^{c(M)-1} deg( e_{i-1}(y_2..y_{n-r}) * e_{r-i}(x_1..x_r) * e_{n-r}(y_1..y_{n-r}) ),
    evaluated modulo the prime 2^61-1 at two random points (the result must be the same constant);
  * validates the implementation (uniform formula, g_1 = beta, g(-1) = (-1)^{c}, duality, multiplicativity);
  * checks the quadratic claims (g_2 >= 0; connected one-step monotonicity; g_2(M) >= g_2(M\\e)+g_2(M/e);
    equality g_M = g_{M/e} / g_{M\\e} when the other minor is disconnected), the marked-localization identity of
    inputs/marked-localization.md and the mixed identity (1) of quadratic.md in every degree;
  * checks the nominal-penultimate claim g_{d-1} >= 0, d = min(r, corank) >= 2, and, for connected M with
    2 <= r <= corank, the one-ray formula, the identity A(N) = omega(N^+), the crowding zero, the grouping formula
    of inputs/positive-excess-grouping.md, the occupation transfer (2) and per-receiver nonnegativity.
None of this is used by the proofs; it only tests them.  Usage:  python3 verify-quadratic-penultimate-small.py [NMAX]
(default NMAX = 7, about one minute on one core; NMAX = 8 takes much longer and is not part of the replay)."""
import random
import sys
import time
from fractions import Fraction
from math import factorial

P = (1 << 61) - 1


def pc(x):
    return bin(x).count('1')


def subsets_of(X):
    S = X
    while True:
        yield S
        if S == 0:
            return
        S = (S - 1) & X


def closure(n, rk, S):
    r = rk[S]; c = S
    for f in range(n):
        if not (S >> f) & 1 and rk[S | (1 << f)] == r:
            c |= 1 << f
    return c


def flats(n, rk):
    return sorted({closure(n, rk, S) for S in range(1 << n)}, key=lambda F: (rk[F], F))


def loops(n, rk):
    return [e for e in range(n) if rk[1 << e] == 0]


def coloops(n, rk):
    full = (1 << n) - 1
    return [e for e in range(n) if rk[full & ~(1 << e)] < rk[full]]


def components(n, rk):
    parent = list(range(n))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]; a = parent[a]
        return a
    for S in range(1, 1 << n):
        k = pc(S)
        if rk[S] != k - 1:
            continue
        T = S; ok = True
        while T:
            b = T & -T; T ^= b
            if rk[S ^ b] != k - 1:
                ok = False; break
        if ok:
            els = [e for e in range(n) if (S >> e) & 1]
            for e in els[1:]:
                parent[find(e)] = find(els[0])
    comps = {}
    for e in range(n):
        comps[find(e)] = comps.get(find(e), 0) | (1 << e)
    return list(comps.values())


def ncomp(n, rk):
    return len(components(n, rk))


def connected(n, rk):
    return n >= 1 and ncomp(n, rk) == 1


def restrict(n, rk, X):
    els = [e for e in range(n) if (X >> e) & 1]; m = len(els)
    out = [0] * (1 << m)
    for S in range(1 << m):
        T = 0
        for i, e in enumerate(els):
            if (S >> i) & 1:
                T |= 1 << e
        out[S] = rk[T]
    return m, out


def contract_set(n, rk, F):
    rF = rk[F]
    return restrict(n, [rk[S | F] - rF for S in range(1 << n)], ((1 << n) - 1) & ~F)


def delete(n, rk, e):
    return restrict(n, rk, ((1 << n) - 1) & ~(1 << e))


def contract(n, rk, e):
    return contract_set(n, rk, 1 << e)


def dual(n, rk):
    full = (1 << n) - 1; r = rk[full]
    return n, [pc(S) - r + rk[full & ~S] for S in range(1 << n)]


def free_ext(n, rk):
    full = (1 << n) - 1; r = rk[full]
    return n + 1, [rk[S & full] if not (S >> n) & 1 else min(rk[S & full] + 1, r) for S in range(1 << (n + 1))]


# ---------------------------------------------------------------- enumeration
def element_sigs(n, rk):
    fl = flats(n, rk)
    return [tuple(sorted((rk[F], pc(F)) for F in fl if (F >> e) & 1)) for e in range(n)]


def inv_key(n, rk):
    return (rk[(1 << n) - 1], tuple(sorted((rk[S], pc(S)) for S in range(1 << n))), tuple(sorted(element_sigs(n, rk))))


def isomorphic(n, a, b):
    sa, sb = element_sigs(n, a), element_sigs(n, b)
    if sorted(sa) != sorted(sb):
        return False
    order = sorted(range(n), key=lambda e: sum(1 for f in range(n) if sa[f] == sa[e]))
    phi = [-1] * n; used = [False] * n

    def ok(k):
        new = order[k]; old = order[:k]
        for T in range(1 << k):
            S1 = 1 << new; S2 = 1 << phi[new]
            for i in range(k):
                if (T >> i) & 1:
                    S1 |= 1 << old[i]; S2 |= 1 << phi[old[i]]
            if a[S1] != b[S2]:
                return False
        return True

    def bt(k):
        if k == n:
            return True
        e = order[k]
        for f in range(n):
            if not used[f] and sb[f] == sa[e]:
                phi[e] = f; used[f] = True
                if ok(k) and bt(k + 1):
                    return True
                used[f] = False
        return False
    return bt(0)


def extensions(n, rk):
    full = (1 << n) - 1; r = rk[full]
    res = [[rk[S & full] + ((S >> n) & 1) for S in range(1 << (n + 1))]]      # coloop
    fl = flats(n, rk)
    hyps = [F for F in fl if rk[F] == r - 1]
    colines = [F for F in fl if rk[F] == r - 2]
    by_h = [[ci for ci, L in enumerate(colines) if (H & L) == L] for H in hyps]
    inc = [0] * len(colines); exc = [0] * len(colines); chosen = []; subs = []

    def bt(h):
        if h == len(hyps):
            subs.append(set(chosen)); return
        for take in (False, True):
            bad = False
            for ci in by_h[h]:
                if take:
                    inc[ci] += 1
                else:
                    exc[ci] += 1
                if inc[ci] >= 2 and exc[ci] >= 1:
                    bad = True
            if not bad:
                if take:
                    chosen.append(hyps[h])
                bt(h + 1)
                if take:
                    chosen.pop()
            for ci in by_h[h]:
                if take:
                    inc[ci] -= 1
                else:
                    exc[ci] -= 1
    bt(0)
    clo = [closure(n, rk, S) for S in range(1 << n)]
    for Hs in subs:
        cut = {F for F in fl if all(H in Hs for H in hyps if (H & F) == F)}
        new = [0] * (1 << (n + 1))
        for S in range(1 << n):
            new[S] = rk[S]
            new[S | (1 << n)] = rk[S] + (0 if clo[S] in cut else 1)
        res.append(new)
    return res


def all_matroids(nmax):
    levels = {0: [[0]]}
    for n in range(nmax):
        buckets = {}; reps = []
        for rk in levels[n]:
            for new in extensions(n, rk):
                lst = buckets.setdefault(inv_key(n + 1, new), [])
                if not any(isomorphic(n + 1, new, old) for old in lst):
                    lst.append(new); reps.append(new)
        levels[n + 1] = reps
    return levels


# ---------------------------------------------------------------- localization
def loc_integral(n, factor, keys, pts=2, seed=1):
    rng = random.Random(seed); res = []; full = (1 << n) - 1
    order = sorted(range(1, 1 << n), key=pc)
    for _ in range(pts):
        z = rng.sample(range(1, P), n)
        dp = {(1 << x, x): factor(0, x, n == 1, z[x]) for x in range(n)}
        for S in order:
            if S == full:
                continue
            k = pc(S)
            for last in range(n):
                cur = dp.get((S, last))
                if not cur:
                    continue
                for y in range(n):
                    if (S >> y) & 1:
                        continue
                    f = factor(S, y, k == n - 1, z[y])
                    inv = pow((z[last] - z[y]) % P, P - 2, P)
                    tgt = dp.setdefault((S | (1 << y), y), {})
                    for (a, b), c1 in cur.items():
                        c1 = c1 * inv % P
                        for (a2, b2), c2 in f.items():
                            kk = (a + a2, b + b2)
                            tgt[kk] = (tgt.get(kk, 0) + c1 * c2) % P
        tot = {}
        for last in range(n):
            for kk, c in dp.get((full, last), {}).items():
                tot[kk] = (tot.get(kk, 0) + c) % P
        res.append({kk: tot.get(kk, 0) for kk in keys})
    assert all(r_ == res[0] for r_ in res), 'localization sum is not constant'
    return {kk: (v if v < P // 2 else v - P) for kk, v in res[0].items()}


def mixed(n, parts, keys):
    """parts: (rk, kind, var): kind 'x' -> e_*(x^rk) [var], 'yall' -> e_*(y^rk) [var],
    'yp' -> e_*(y^rk without y_1 = last element) [var], 'top' -> e_top(y^rk)."""
    def factor(S, x, last, zx):
        poly = {(0, 0): 1}; y = (-zx) % P
        for rk, kind, var in parts:
            b = rk[S | (1 << x)] > rk[S]
            mono = (1, 0) if var == 0 else (0, 1)
            if kind == 'x' and b:
                f = {(0, 0): 1, mono: zx % P}
            elif kind in ('yall', 'yp') and not b and not (kind == 'yp' and last):
                f = {(0, 0): 1, mono: y}
            elif kind == 'top' and not b:
                f = {(0, 0): y}
            else:
                continue
            new = {}
            for (a, c), v in poly.items():
                for (a2, c2), v2 in f.items():
                    new[(a + a2, c + c2)] = (new.get((a + a2, c + c2), 0) + v * v2) % P
            poly = new
        return poly
    return loc_integral(n, factor, keys)


GC = {}


def g_poly(n, rk):
    key = (n, tuple(rk))
    if key in GC:
        return GC[key]
    if n == 0:
        g = [1]
    elif loops(n, rk) or coloops(n, rk):
        g = [0]
    else:
        r = rk[(1 << n) - 1]
        tot = mixed(n, [(rk, 'x', 0), (rk, 'yp', 1), (rk, 'top', None)], [(r - i, i - 1) for i in range(1, r + 1)])
        sg = (-1) ** (ncomp(n, rk) - 1)
        g = [0] + [sg * tot[(r - i, i - 1)] for i in range(1, r + 1)]
        while len(g) > 1 and g[-1] == 0:
            g.pop()
    GC[key] = g
    return g


def cf(g, i):
    return g[i] if 0 <= i < len(g) else 0


def omega(n, rk):
    return cf(g_poly(n, rk), rk[(1 << n) - 1])


def A_of(n, rk):
    return omega(*free_ext(n, rk))


def beta(n, rk):
    r = rk[(1 << n) - 1]
    return (-1) ** r * sum((-1) ** pc(S) * rk[S] for S in range(1 << n))


def delta(rk, X):
    return 2 * rk[X] - pc(X)


def lam(rk, X, Pm):
    return rk[X] + rk[Pm] - rk[X | Pm]


# ---------------------------------------------------------------- checks
FAILS = []
STATS = {}


def note(k, v=1):
    STATS[k] = STATS.get(k, 0) + v


def fail(msg):
    FAILS.append(msg); print('FAIL', msg, flush=True)


def check_implementation():
    for n in range(2, 9):
        for r in range(1, n):
            rk = [min(r, pc(S)) for S in range(1 << n)]
            exp = [0] + [factorial(n - i - 1) // (factorial(r - i) * factorial(n - r - i) * factorial(i - 1))
                         for i in range(1, min(r, n - r) + 1)]
            if g_poly(n, rk) != exp:
                fail(('uniform formula', r, n))
            note('uniform matroids checked')


def check_basic(n, rk, tag):
    g = g_poly(n, rk)
    if n >= 1 and not loops(n, rk) and not coloops(n, rk):
        c = ncomp(n, rk)
        if sum(x * (-1) ** i for i, x in enumerate(g)) != (-1) ** c:
            fail(('g(-1)', tag))
        if cf(g, 1) != beta(n, rk):
            fail(('beta', tag))
        prod = [1]
        for C in components(n, rk):
            gc = g_poly(*restrict(n, rk, C))
            new = [0] * (len(prod) + len(gc) - 1)
            for i, a in enumerate(prod):
                for j, b in enumerate(gc):
                    new[i + j] += a * b
            prod = new
        while len(prod) > 1 and prod[-1] == 0:
            prod.pop()
        if prod != g:
            fail(('multiplicativity', tag))
    if g_poly(*dual(n, rk)) != g:
        fail(('duality', tag))
    note('implementation sanity checks')


def check_quadratic(n, rk, tag):
    g = g_poly(n, rk); r = rk[(1 << n) - 1]
    if cf(g, 2) < 0:
        fail(('QUADRATIC NEGATIVE', tag, g))
    note('matroids: g_2 >= 0 checked')
    if n < 3 or not connected(n, rk):
        return
    for e in range(n):
        m, rD = delete(n, rk, e); _, rK = contract(n, rk, e)
        cD, cK = connected(m, rD), connected(m, rK)
        gD, gK = g_poly(m, rD), g_poly(m, rK)
        loc = mixed(m, [(rK, 'yp', 1), (rK, 'x', 0), (rD, 'top', None)], [(r - i, i - 1) for i in range(1, r + 1)])
        if any(loc[(r - i, i - 1)] != cf(g, i) for i in range(1, r + 1)):
            fail(('marked-localization identity', tag, e))
        note('marked-localization identities (all degrees)')
        if cD and cK:
            if cf(g, 2) - cf(gD, 2) - cf(gK, 2) < 0:
                fail(('g2(M) < g2(D)+g2(K)', tag, e))
            mix = mixed(m, [(rD, 'x', 0), (rD, 'yp', 1), (rK, 'top', None)], [(r - i, i - 2) for i in range(2, r + 1)])
            for i in range(2, r + 1):
                if mix[(r - i, i - 2)] != cf(g, i) - cf(gD, i) - cf(gK, i):
                    fail(('identity (1)', tag, e, i))
                if cf(g, i) - cf(gD, i) - cf(gK, i) < 0:
                    note('higher-degree difference g_i(M)-g_i(D)-g_i(K) < 0, i=%d' % i)
            note('(M,e) with both minors connected: identity (1) and quadratic inequality')
        else:
            if not (cD or cK):
                fail(('both minors disconnected', tag, e))
            if (not cD and gK != g) or (not cK and gD != g):
                fail(('series/parallel equality', tag, e))
            note('(M,e) with one minor disconnected: g equality')
        if (cD and cf(g, 2) < cf(gD, 2)) or (cK and cf(g, 2) < cf(gK, 2)):
            fail(('MONOTONICITY', tag, e))


def check_penultimate(n, rk, tag):
    full = (1 << n) - 1; r = rk[full]; d = min(r, n - r)
    g = g_poly(n, rk)
    if d >= 2:
        if cf(g, d - 1) < 0:
            fail(('PENULTIMATE NEGATIVE', tag, g))
        note('matroids with d >= 2: g_{d-1} >= 0 checked')
    if not (2 <= r <= n - r and connected(n, rk)):
        return
    gpen = cf(g, r - 1)
    fl = [F for F in flats(n, rk) if F not in (0, full)]
    bases = [S for S in range(1 << n) if pc(S) == r and rk[S] == r]
    val = mixed(n, [(rk, 'yall', 1), (rk, 'top', None)], [(0, r - 1)])[(0, r - 1)]
    if val != A_of(n, rk):
        fail(('A(N) = omega(N^+)', tag))
    a = {}
    for F in fl:
        mC, rC = contract_set(n, rk, F)
        a[F] = A_of(*restrict(n, rk, F)) * (-1) ** (ncomp(mC, rC) - 1) * omega(mC, rC)
    for I in bases[:2] + bases[-1:]:
        if sum((rk[F] - pc(I & F)) * a[F] for F in fl) != gpen:
            fail(('one-ray formula', tag, I))
    note('connected 2 <= r <= corank: ray formula')
    pair = next(((I1, I2) for i, I1 in enumerate(bases) for I2 in bases[i + 1:] if I1 & I2 == 0), None)
    if pair is None:
        if gpen != 0:
            fail(('crowding zero', tag))
        note('no two disjoint bases: g_{r-1} = 0')
        return
    R = full & ~(pair[0] | pair[1])
    w = lambda X: delta(rk, X) + pc(R & X)

    def occ(H, Pm):
        dH = delta(rk, H); lH = lam(rk, H, Pm)
        T = [X for X in subsets_of(H) if X and delta(rk, X) == dH and lam(rk, X, Pm) == lH]
        xH = int(all(X == H for X in T))
        xa = {e: int(not any(X != H and (X >> e) & 1 for X in T)) if (H >> e) & 1 else 0 for e in range(n)}
        return T, xH, xa, dH * xH + sum(xa[e] for e in range(n) if (R >> e) & 1), dH
    total = 0; recv = {}
    for H in fl:
        mC, rC = contract_set(n, rk, H)
        others = [e for e in range(n) if not (H >> e) & 1]
        Cs = []; prod = 1; ok = True
        for C in components(mC, rC):
            mm, rr = restrict(mC, rC, C)
            if mm - 2 * rr[(1 << mm) - 1] <= 0 or omega(mm, rr) <= 0:
                ok = False; break
            prod *= omega(mm, rr)
            Cs.append(sum(1 << e for i, e in enumerate(others) if (C >> i) & 1))
        AH = A_of(*restrict(n, rk, H)) if ok else 0
        if not ok or AH == 0:
            continue
        s = len(Cs)
        T, xH, xa, eta, dH = occ(H, full & ~H)
        if dH > 1 or any(X and delta(rk, X) < dH for X in subsets_of(H)):
            fail(('deficit bounds', tag, H))
        if any(A_of(*restrict(n, rk, X)) != AH for X in T):
            fail(('A constant on tight sets', tag, H))
        total += (-1) ** (s - 1) * AH * prod * eta
        note('groups')
        for B in Cs:
            Hj = full & ~B
            if s >= 2:
                _, xj, xaj, _, _ = occ(Hj, B)
                bad = xj != xH or any(xaj[e] != xa[e] for e in range(n) if (R >> e) & 1 and (H >> e) & 1)
                bad = bad or (xH == 0 and any(xaj[e] for e in range(n) if (R >> e) & 1 and (Hj >> e) & 1 and not (H >> e) & 1))
                if bad:
                    fail(('occupation transfer (2)', tag, H, Hj))
                note('occupation transfer checks')
            alloc = Fraction(w(Hj)) if xH else Fraction(eta, s)
            recv[Hj] = recv.get(Hj, 0) + (-1) ** (s - 1) * AH * prod * alloc
    if total != 2 * gpen:
        fail(('grouping formula', tag, total, 2 * gpen))
    if sum(recv.values()) != 2 * gpen or any(v < 0 for v in recv.values()):
        fail(('receiver allocation', tag))
    note('two disjoint bases: grouping formula and receiver totals')


def main():
    nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 7
    t0 = time.time()
    check_implementation()
    levels = all_matroids(nmax)
    counts = [len(levels[k]) for k in range(nmax + 1)]
    print('matroid counts n=0..%d:' % nmax, counts, flush=True)
    if counts != [1, 2, 4, 8, 17, 38, 98, 306, 1724][:nmax + 1]:
        fail(('enumeration counts', counts))
    for n in range(nmax + 1):
        for idx, rk in enumerate(levels[n]):
            tag = (n, idx)
            check_basic(n, rk, tag)
            check_quadratic(n, rk, tag)
            check_penultimate(n, rk, tag)
        print('n=%d done (%.0fs)' % (n, time.time() - t0), flush=True)
    for k in sorted(STATS):
        print('  %-80s %d' % (k, STATS[k]))
    print('failures:', len(FAILS))
    print('ALL CHECKS PASSED' if not FAILS else 'SOME CHECKS FAILED')
    return 1 if FAILS else 0


if __name__ == '__main__':
    sys.exit(main())
