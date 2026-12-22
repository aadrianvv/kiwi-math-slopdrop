#!/usr/bin/env python3
"""Exact (rational arithmetic) test of the chart construction in PROOF.md, sections 3-6.

The non-archimedean field is imitated by rationals with t = 10^-T: a number is called
"infinite"/"infinitesimal" when its size leaves [10^-(T/2), 10^(T/2)].  Every identity and every
sign is checked exactly; only the classification finite/infinite uses that threshold.

usage: check_charts.py n k s count seed [special]
prints how many configurations ended in each outcome; any failure raises AssertionError.
"""
import sys, random, itertools
from collections import deque
from fractions import Fraction as F
T = 60
TESTTOOL = True
BIG = F(10) ** (T // 2)
ZERO = F(0)
sg = lambda x: (x > 0) - (x < 0)
inf = lambda x: abs(x) > BIG
tiny = lambda x: abs(x) * BIG < 1            # standard part 0

def solve(rows, rhs):
    """x with sum_j x_j rows[j] = rhs[i] for each rhs; None if rows (square) dependent."""
    m = len(rows)
    A = [[rows[j][i] for j in range(m)] + [b[i] for b in rhs] for i in range(m)]
    for c in range(m):
        p = max(range(c, m), key=lambda r: abs(A[r][c]))
        if A[p][c] == 0: return None
        A[c], A[p] = A[p], A[c]
        q = A[c][c]; A[c] = [a / q for a in A[c]]
        for r in range(m):
            if r != c and A[r][c] != 0:
                q = A[r][c]; A[r] = [a - q * b for a, b in zip(A[r], A[c])]
    return [[A[j][m + i] for j in range(m)] for i in range(len(rhs))]

def det(M):
    M = [list(r) for r in M]; d = F(1); n = len(M)
    for c in range(n):
        p = max(range(c, n), key=lambda r: abs(M[r][c]))
        if M[p][c] == 0: return ZERO
        if p != c: M[c], M[p] = M[p], M[c]; d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            if M[r][c] != 0:
                q = M[r][c] / M[c][c]; M[r] = [a - q * b for a, b in zip(M[r], M[c])]
    return d

def relation(vs):
    """a nonzero linear relation among the vectors vs (more vectors than coordinates, or dependent)."""
    m, n = len(vs), len(vs[0])
    A = [[vs[j][i] for j in range(m)] for i in range(n)]
    piv = []; r = 0
    for c in range(m):
        p = next((i for i in sorted(range(r, n), key=lambda i: -abs(A[i][c])) if A[i][c] != 0), None)
        if p is None: 
            x = [ZERO] * m; x[c] = F(1)
            for i, pc in enumerate(piv): x[pc] = -A[i][c]
            return x
        A[r], A[p] = A[p], A[r]; q = A[r][c]; A[r] = [a / q for a in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                q = A[i][c]; A[i] = [a - q * b for a, b in zip(A[i], A[r])]
        piv.append(c); r += 1
    return None

def sphere(p):
    q = sum(a * a for a in p); return [2 * a / (q + 1) for a in p] + [(q - 1) / (q + 1)]

def interior(U, n):
    """0 in int conv of the standard parts (LP in floating point; only used to accept test inputs)."""
    import numpy as np
    from scipy.optimize import linprog
    P = np.array([[float(x) for x in p] for p in U]); N = len(U)
    if np.linalg.matrix_rank(P, tol=1e-7) < n: return False
    r = linprog([0] * N + [-1], A_eq=np.hstack([np.vstack([P.T, np.ones(N)]), np.zeros((n + 1, 1))]),
                b_eq=[0] * n + [1], A_ub=np.hstack([-np.eye(N), np.ones((N, 1))]), b_ub=np.zeros(N),
                bounds=[(0, None)] * (N + 1))
    return r.status == 0 and r.x[-1] > 1e-6

def gen(n, N, rng):
    """N distinct rational points of the unit sphere (so: convex position), many of them in clusters of
    several infinitesimal scales and in coordinate subspheres (so: exact positive circuits through 0,
    and coplanar groups, i.e. non-simple polytopes)."""
    while True:
        mode = rng.random(); par = []
        centres = []
        for _ in range(rng.randint(n + 1, N)):
            if mode < .2: J = list(range(n))
            else:
                a = rng.choice([1, 1, 2, 2, 3, n]); J = sorted(rng.sample(range(n), min(a, n)))
            centres.append((J, [F(rng.randint(-6, 6), rng.randint(1, 4)) for _ in J[1:]], rng.choice([1, -1])))
        U = []
        for i in range(N):
            J, p, e = centres[i] if i < len(centres) else rng.choice(centres)
            if i >= len(centres) or rng.random() < .3:
                if rng.random() < .3: J, p = list(range(n)), None
            if p is None:                      # leave the subsphere: rotate slightly out of it
                J0, p0, e = rng.choice(centres); u0 = [ZERO] * n
                q = sphere(p0) if len(J0) > 1 else [F(1)]
                for a, j in zip(q, J0): u0[j] = e * a
                # rational point near u0 : stereographic coordinates from a random pole axis
                ax = rng.randrange(n)
                if u0[ax] == 1: u0 = [-a for a in u0]
                w = [u0[j] / (1 - u0[ax]) for j in range(n) if j != ax]
                w = [a + rng.choice([0, 1, -1, 2]) * F(1, 10 ** (T * rng.randint(1, 3))) for a in w]
                q = sphere(w); u = q[:-1]; u.insert(ax, q[-1])
            else:
                pp = [a + rng.choice([0, 1, -1, 3]) * F(1, 10 ** (T * rng.randint(1, 3))) for a in p] if len(p) else p
                q = sphere(pp) if len(J) > 1 else [F(1)]
                u = [ZERO] * n
                for a, j in zip(q, J): u[j] = e * a
            U.append(u)
        if len({tuple(u) for u in U}) == N and interior(U, n): return U

def normalise(rel):
    m = max(abs(a) for a in rel); return [a / m for a in rel]

def gen_special(n, k, rng):
    """configurations aimed at the bad case m = n: n points of the equator with 0 in their simplex, big
    infinitesimal clusters at few places, some cluster members with exactly vanishing coordinates."""
    N = k * (n + 1)
    while True:
        eq = []
        while len(eq) < n:
            p = [F(rng.randint(-4, 4), rng.randint(1, 3)) for _ in range(n - 2)]
            u = (sphere(p) if n > 2 else [F(rng.choice([1, -1]))]) + [ZERO]
            if u not in eq: eq.append(u)
        extra = []
        for _ in range(rng.randint(2, 4)):
            extra.append([F(rng.randint(-4, 4), rng.randint(1, 3)) * rng.choice([0, 1, 1]) for _ in range(n - 1)])
        U = list(eq); wts = [rng.choice([1, 1, 5]) for _ in extra]
        while len(U) < N:
            p = rng.choices(extra, wts)[0]; ex = rng.randint(1, 3)
            keep = rng.random() < .5
            q = [a if (keep and rng.random() < .6) else a + rng.randint(-3, 3) * F(1, 10 ** (T * ex)) for a in p]
            U.append(sphere(q))
            if rng.random() < .15 and len(U) < N:     # move a point near an equator point, staying on the equator or not
                j = rng.randrange(n); v = eq[j]
                if v[0] != 1:
                    w = [c / (1 - v[0]) for c in v[1:]]
                    w = [c + rng.randint(-2, 2) * F(1, 10 ** (T * rng.randint(1, 3))) * (1 if (l < n - 2 or rng.random() < .5) else 0) for l, c in enumerate(w)]
                    z = sphere(w); U.append([z[-1]] + z[:-1])
        rng.shuffle(U)
        if len({tuple(u) for u in U}) == N and interior(U, n): return U

class Chart:
    """N, relation rows (dict i->sign), h (dict i->real), lam (list)."""

def finish(H, n, B, S, blocks):
    """Section 5: from B, S and blocks [(T, pivot or None, coefficient dict)] make the chart and classify it.
    blocks are in the order of removal."""
    N = len(H); e = [F(1)] + [ZERO] * n
    al = dict(zip(B, solve([H[b] for b in B], [e])[0]))
    assert not any(inf(a) for a in al.values())
    lam = [None] * N; h = {}; zminus = None; kind = None; start = {}
    def lower(extra, val):                       # e + val * extra = sum alpha' b
        return dict(zip(B, solve([H[b] for b in B], [[a + val * c for a, c in zip(e, H[extra])]])[0]))
    preset = {}
    if S:
        v = S[0]; al = lower(v, F(1)); h[v] = F(-1); start = {v: 1}; kind = 'C2:s'
    elif any(a < 0 for a in al.values()):
        b = min(B, key=lambda b: al[b]); start = {b: 1}; kind = 'C2:neg'
    elif any(p is None for _, p, _ in blocks):
        T_, _, c = next(x for x in blocks if x[1] is None)
        y0 = next(y for y in T_ if c[y] != 0); y1 = next(y for y in T_ if c[y] * c[y0] < 0)
        al = lower(y0, abs(c[y0])); h[y0] = F(-1); start = {y0: 1, y1: 1}; kind = 'C2:dep'
    else:
        att = [x for x in blocks if x[1] in B and al[x[1]] > 0]
        if att:
            T_, b, c = att[0]
            y0 = max(T_, key=lambda y: c[y]); assert c[y0] * (n + 1) >= 1
            y1 = min(T_, key=lambda y: c[y]); assert c[y1] < 0     # convex position
            ka = dict(zip(B, solve([H[x] for x in B], [H[y0]])[0]))
            D = F(1)
            while abs(D * c[y0] * ka[b]) > F(1, 2): D /= 2
            x = al[b] / (1 - D * c[y0] * ka[b]); assert x > 0
            al = {q: (al[q] + D * c[y0] * x * ka[q]) if q != b else x for q in B}
            h[y0] = -D; start = {y0: 1, y1: 1}; kind = 'C2:pos'
        else:
            kind = 'product'
    for b in B:
        h[b] = F(sg(al[b])); lam[b] = abs(al[b]) if al[b] != 0 else F(1)
    for v in S: lam[v] = F(1)
    rows = []
    for T_, p, c in reversed(blocks):
        f = lam[p] if p is not None else F(1)
        for y in T_: lam[y] = f * abs(c[y]) if c[y] != 0 else F(1)
        row = {y: -sg(c[y]) for y in T_ if c[y] != 0}
        if p is not None: row[p] = 1
        rows.append(row)
    # ---- exact checks ----
    assert all(l > 0 and not inf(l) for l in lam)
    for row in rows:
        assert all(sum(s * lam[i] * H[i][j] for i, s in row.items()) == 0 for j in range(n + 1))
    assert all(sum(s * lam[i] * H[i][j] for i, s in h.items()) == e[j] for j in range(n + 1))
    if kind != 'product':
        z = [ZERO] * N
        for i, a in start.items(): z[i] = F(a)
        for T_, p, c in reversed(blocks):
            if p is not None and z[p] != 0:
                y = max((y for y in T_ if c[y] > 0), key=lambda y: c[y]); z[y] += z[p]
        # z may already carry the start values inside a block with pivot value 0
        for row in rows: assert sum(s * z[i] for i, s in row.items()) == 0
        hz = sum(s * z[i] for i, s in h.items()); assert hz < 0 and min(z) >= 0
        z0 = [a * (-hz) + b for a, b in zip(lam, z)]
        assert min(z0) > 0 and sum(s * z0[i] for i, s in h.items()) == 0
        for row in rows: assert sum(s * z0[i] for i, s in row.items()) == 0
        m = 1
    else:
        Mp = [b for b in B if al[b] > 0]; m = len(Mp); z0 = None
        assert m >= 2 and all(b not in row for b in Mp for row in rows) and all(h[b] == 0 for b in B if b not in Mp)
    c = Chart(); c.rows, c.h, c.lam, c.m, c.kind, c.z0 = rows, h, lam, m, kind, z0
    c.Mp = [b for b in B if h[b] == 1] if m > 1 else []
    return c

def remove(H, R, keep, n):
    out = [i for i in R if i not in keep][:n + 2]; assert len(out) == n + 2
    r = relation([H[i] for i in out]); w = max(range(n + 2), key=lambda j: abs(r[j]))
    c = {out[j]: -r[j] / r[w] for j in range(n + 2) if j != w}
    return ([i for i in out if i != out[w]], out[w], c)

def barbasis(H, idx):
    B = []
    for i in idx:                                 # greedy on standard parts
        t = B + [i]
        G = [[sum(a * b for a, b in zip(H[p], H[q])) for q in t] for p in t]
        if not tiny(det(G)): B = t
        if len(B) == len(H[0]): return B
    return None

def base(H, W, n, stats):
    """Lemma A + Lemma B on 2n+2 points.  returns (B, block)."""
    best = None
    for B in itertools.combinations(W, n + 1):
        d = det([H[i] for i in B])
        if tiny(d): continue
        C = [i for i in W if i not in B]; dc = abs(det([H[i] for i in C]))
        if dc == 0:
            r = normalise(relation([H[i] for i in C])); stats['dep'] = stats.get('dep', 0) + 1
            return list(B), (C, None, dict(zip(C, r)))
        if best is None or dc > best[0]: best = (dc, list(B), C)
    _, B, C = best
    be = dict(zip(B, solve([H[y] for y in C], [H[x] for x in B])))
    ka = dict(zip(C, solve([H[x] for x in B], [H[y] for y in C])))
    be = {x: dict(zip(C, be[x])) for x in B}; ka = {y: dict(zip(B, ka[y])) for y in C}
    fin = [x for x in B if not any(inf(v) for v in be[x].values())]
    assert fin, 'Lemma A fails'
    e = [F(1)] + [ZERO] * n
    al = dict(zip(B, solve([H[b] for b in B], [e])[0]))
    top = {z: max(abs(v) for v in be[z].values()) for z in B}
    heavy = {z: [y for y in C if not tiny(be[z][y] / top[z])] for z in B}
    touch = {y: [b for b in B if not tiny(ka[y][b])] for y in C}
    def path_tool():
        """Lemma 5.2 for every infinite row z and every i touching z: yields (B2, block, coefficients of e)"""
        for z in B:
            if z in fin: continue
            prev = {z: None}; dq = deque([z]); x = None
            while dq and x is None:
                a = dq.popleft()
                for y in heavy[a]:
                    for b in touch[y]:
                        if b not in prev and x is None:
                            prev[b] = (a, y); dq.append(b)
                            if b in fin: x = b
            assert x is not None, 'no path to a finite row'
            ys = []; J = [x]; cur = x
            while prev[cur]: cur, y = prev[cur]; J.append(cur); ys.append(y)
            ys.reverse()
            for i in C:
                if tiny(ka[i][z]): continue
                M2 = [b for b in B if b not in J] + [i] + ys[:-1]; assert len(set(M2)) == n
                X2 = [w for w in W if w not in M2]
                r = normalise(relation([H[w] for w in X2]))
                ok = [j for j in range(n + 2) if not tiny(r[j]) and not tiny(det([H[w] for w in M2 + [X2[j]]]))]
                assert ok, 'robustness fails'
                stats['path-tool ok'] = stats.get('path-tool ok', 0) + 1
                if len(ys) > 1: stats['  of these with path length>1'] = stats.get('  of these with path length>1', 0) + 1
                w = X2[ok[0]]; B2 = M2 + [w]; T_ = [v for v in X2 if v != w]
                yield B2, (T_, w, {X2[j]: -r[j] / r[ok[0]] for j in range(n + 2) if X2[j] != w}), solve([H[b] for b in B2], [e])[0]
    alt = list(path_tool()) if TESTTOOL else path_tool()
    x = next((x for x in fin if al[x] != 0), fin[0])
    if al[x] != 0 or min(al.values()) < 0 or sum(a > 0 for a in al.values()) <= n - 1: return B, (C, x, be[x])
    stats['Lemma B used'] = stats.get('Lemma B used', 0) + 1       # m = n, single finite row x
    assert len(fin) == 1
    for B2, blk, a2 in alt:
        if a2[-1] != 0 or min(a2) < 0 or sum(a > 0 for a in a2) <= n - 1: return B2, blk
    raise AssertionError('Lemma B fails')

def make(U, n, k, s, stats):
    N = len(U); H = [[F(1)] + list(u) for u in U]; R = list(range(N)); blocks = []
    if s:
        keep = barbasis(H, R)
        for _ in range(k - 1):
            b = remove(H, R, keep, n); blocks.append(b); R = [i for i in R if i not in b[0]]
        return finish(H, n, keep, [i for i in R if i not in keep], blocks)
    if k > 2:                                     # keep <= 2n points with 0 in the interior (Steinitz)
        keep = list(R)
        for i in R:
            if len(keep) <= 2 * n: break
            t = [j for j in keep if j != i]
            if interior([U[j] for j in t], n): keep = t
        while len(R) > 2 * n + 2:
            b = remove(H, R, keep, n); blocks.append(b); R = [i for i in R if i not in b[0]]
    B, b = base(H, R, n, stats)
    return finish(H, n, B, [], blocks + [b])

if __name__ == '__main__':
    n, k, s, cnt, seed = map(int, sys.argv[1:6]); rng = random.Random(seed); st = {}; stats = {}
    for _ in range(cnt):
        U = gen_special(n, k, rng) if len(sys.argv) > 6 else gen(n, k * (n + 1) + s, rng); c = make(U, n, k, s, stats)
        if s == 0: assert c.m <= max(1, n - 1)
        key = c.kind + ('' if c.m == 1 else ' m=%d' % c.m); st[key] = st.get(key, 0) + 1
    print('n=%d N=%d d=%d  tested %d  outcomes %s  internal %s' % (n, k * (n + 1) + s, k * n + s, cnt, dict(sorted(st.items())), stats))
