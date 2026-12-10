"""Independent replay (verification campaign 2026-12) of the Wave 2.6 constructions.

Written from the statements in PROOF.md / supporting/*.md, not from the bundled scripts.
For each generator set G (integer points) it takes candidate facet hyperplanes from
qhull, re-derives every facet inequality in exact integer arithmetic from the generators
on it, checks exactly that every generator satisfies it (so the inequalities define a
polytope containing the hull: a missed facet could only make the checks below fail,
never pass falsely), enumerates all lattice points of the bounding box against the
exact inequalities, and calls a lattice point a vertex iff the normals of the facets
tight at it have full rank; every other lattice point found is certified a nonvertex
(and a point of the hull) as the midpoint of two generators.

Checked:
  d=3: the 18-point polytope of 06h  -> 18 vertices, 5 nonvertex lattice points;
  d=4: the 37-vertex witness P of 06  -> 37 vertices, nonvertices exactly e_0..e_4;
       Q+ and Q- of PROOF.md          -> 16 lattice points each, all vertices,
                                          no common vertex of P;
  d=5, d=6: the opposite-orthant lift -> 2^(d+1)+5 vertices, exactly 5 nonvertices.
Requires numpy and scipy (qhull). Role: SANITY-ONLY for d>=4 (hand proofs exist),
an independent second certificate for the d=3 lower bound.
"""
from fractions import Fraction
from itertools import combinations, product
import numpy as np
from scipy.spatial import ConvexHull


def nullvec(rows, D):
    """Integer generator of the 1-dimensional orthogonal complement of the integer rows."""
    M = [[Fraction(x) for x in r] for r in rows]
    piv, r = [], 0
    for c in range(D):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    free = [c for c in range(D) if c not in piv]
    assert len(free) == 1, 'facet points do not span a hyperplane'
    f = free[0]
    v = [Fraction(0)] * D
    v[f] = Fraction(1)
    for i, c in enumerate(piv):
        v[c] = -M[i][f]
    den = 1
    for x in v:
        den = den * x.denominator // np.gcd(den, x.denominator)
    return tuple(int(x * den) for x in v)


def rank(rows):
    M = [[Fraction(x) for x in r] for r in rows]
    r = 0
    D = len(M[0]) if M else 0
    for c in range(D):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]
            M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r


def analyse(G):
    """Return (lattice points of conv G, vertices of conv G), certified exactly.

    qhull only proposes candidate facet hyperplanes.  Each is recomputed exactly from
    the integer generators lying on it and checked to be a valid inequality for all of
    G, so the H-polytope they define CONTAINS conv(G): a missing facet could only add
    spurious points (making the assertions below fail), never hide one.  A lattice point
    of conv(G) whose tight normals have rank D is a vertex; every other reported lattice
    point is certified to be a nonvertex by exhibiting it as a midpoint of two
    lattice points of conv(G).
    """
    G = sorted(set(G))
    D = len(G[0])
    hull = ConvexHull(np.array(G, dtype=float))
    facets = set()
    for eq in hull.equations:
        on = [g for g in G if abs(float(np.dot(eq[:-1], g)) + eq[-1]) < 1e-7]
        n = nullvec([tuple(a - b for a, b in zip(p, on[0])) for p in on[1:]], D)
        h = sum(a * b for a, b in zip(n, on[0]))
        vals = [sum(a * b for a, b in zip(n, g)) - h for g in G]
        if max(vals) > 0:
            n, h, vals = tuple(-a for a in n), -h, [-x for x in vals]
        assert max(vals) <= 0, 'candidate facet is not a valid inequality'
        facets.add((n, h))
    lo = [min(g[i] for g in G) for i in range(D)]
    hi = [max(g[i] for g in G) for i in range(D)]
    cand = [z for z in product(*(range(lo[i], hi[i] + 1) for i in range(D)))
            if all(sum(a * b for a, b in zip(n, z)) <= h for n, h in facets)]
    verts = {z for z in cand
             if rank([n for n, h in facets if sum(a * b for a, b in zip(n, z)) == h]) == D}
    assert verts <= set(G)
    gens = set(G)
    for z in set(cand) - verts:
        # certify z in conv(G) and not a vertex: midpoint of two distinct generators
        assert any(tuple(2 * c - a for c, a in zip(z, g)) in gens for g in G if g != z), z
    return set(cand), verts


def e(i):
    return tuple(int(a == i) for a in range(5))


def drop(x):  # H = {sum x = 1} in Z^5  ->  Z^4, unimodular
    return tuple(x[:4])


# ---- d = 3 -------------------------------------------------------------
V3 = [(-1, -1, 1), (-1, 0, 0), (-1, 0, 1), (-1, 1, 0), (0, -1, 0), (0, -1, 1), (0, 0, -1),
      (0, 1, -1), (0, 1, 1), (0, 2, 0), (1, -1, 0), (1, 0, -1), (1, 0, 1), (1, 1, -1),
      (1, 1, 1), (1, 2, 0), (2, 0, 0), (2, 1, 0)]
L, Vt = analyse(V3)
assert len(Vt) == 18 and L - Vt == {(0, 0, 0), (1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)}
print('d=3: 18 vertices, nonvertices', sorted(L - Vt))

# ---- d = 4 witness P ---------------------------------------------------
Gv = {tuple(e(i)[a] + e(j)[a] - e(k)[a] for a in range(5))
      for k in range(5) for i, j in combinations(range(5), 2) if k not in (i, j)}
pm = {(0, 1): tuple(-1 if a in (0, 1) else 1 for a in range(5)),
      (2, 3): tuple(-1 if a in (2, 3) else 1 for a in range(5))}
Yv = {tuple(2 * e((k + 1) % 5)[a] - e(k)[a] for a in range(5)) for k in range(5)}
P = Gv | set(pm.values()) | Yv
assert len(P) == 37
L4, V4 = analyse([drop(x) for x in P])
E4 = {drop(e(i)) for i in range(5)}
assert V4 == {drop(x) for x in P} and L4 - V4 == E4
print('d=4: P has 37 vertices; nonvertex lattice points are exactly e_0..e_4')

# ---- Q+ and Q- ---------------------------------------------------------
triples = ['012', '013', '014', '023', '024', '034', '123', '124', '134', '234']
neg = {'+': [0, 0, 0, 0, 0, 0, 1, 1, 1, 2], '-': [1, 3, 1, 3, 2, 3, 2, 2, 3, 3]}
pair = {'+': (0, 1), '-': (2, 3)}
Q = {}
for s in '+-':
    sel = set()
    for t, k in zip(triples, neg[s]):
        idx = [int(c) for c in t]
        assert k in idx
        i, j = [a for a in idx if a != k]
        sel.add(tuple(e(i)[a] + e(j)[a] - e(k)[a] for a in range(5)))
    sel.add(pm[pair[s]])
    assert sel <= P and len(sel) == 11
    Q[s] = sel | {e(i) for i in range(5)}
    Lq, Vq = analyse([drop(x) for x in Q[s]])
    assert Lq == Vq == {drop(x) for x in Q[s]} and len(Vq) == 16
assert not (Q['+'] & Q['-'] & P)
print('Q+ and Q-: 16 lattice points each, all vertices; no common vertex of P')

# ---- lifts -------------------------------------------------------------
for r in (1, 2):
    d = 4 + r
    gens = [drop(x) + (0,) * r for x in P]
    for s, sign in (('+', 1), ('-', -1)):
        for x in Q[s]:
            for z in product((0, 1), repeat=r):
                gens.append(drop(x) + tuple(sign * c for c in z))
    Ll, Vl = analyse(gens)
    non = Ll - Vl
    assert len(Vl) == 2 ** (d + 1) + 5, len(Vl)
    assert non == {drop(e(i)) + (0,) * r for i in range(5)}
    print(f'd={d}: lifted polytope has {len(Vl)} = 2^{d + 1}+5 vertices and exactly 5 nonvertex lattice points')
print('ALL INDEPENDENT CHECKS PASSED')
