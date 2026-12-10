"""SANITY-ONLY (verification campaign 2026-12): test the theorem on IRREGULAR triangulations.

The bundled check_sperner_mixed.py only uses the regular (Freudenthal/Kuhn) grid.  The theorem
is stated for an arbitrary triangulation of a simplex, so here we build irregular triangulations
of a non-regular simplex by random stellar subdivisions (inserting a point inside a cell, or on an
edge -- which also puts new vertices on the boundary of the simplex), label them by random
Sperner labelings, and check, with exact rational arithmetic:
  (1) sum_C svol(H_t(C)) = (1+t)^d vol(Delta) coefficientwise (the signed-volume identity);
  (2) the t^r coefficient of every cell with at most r labels vanishes;
then, in floating point, the theorem's inequality
  sum_{C in T_j} diam(C)^(d-j+1) >= d! vol(Delta) / D^(j-1)          (1 <= j <= d+1).
Finally (3) it counts cells with >= j colours under the first-choice labelling on the regular
grid, as a sanity check of the Theta(q^(k-j)) upper-bound discussion.
Standard library only.  Runtime: a few seconds.
"""
from fractions import Fraction as Fr
from itertools import combinations, permutations, product
from math import comb, factorial, dist
from random import Random

rng = Random(20261210)


def det(M):
    n = len(M)
    s = 0
    for p in permutations(range(n)):
        inv = sum(p[i] > p[j] for i in range(n) for j in range(i + 1, n))
        t = Fr(1)
        for i in range(n):
            t *= M[i][p[i]]
        s += -t if inv % 2 else t
    return s


def rand_frac():
    return Fr(rng.randint(1, 97), 98)


def build(d, steps):
    # simplex vertices: a deliberately non-regular simplex with rational coordinates
    corners = [tuple(Fr(0) for _ in range(d))]
    for i in range(d):
        corners.append(tuple(Fr(3 + i) if a == i else Fr(i - a, 2) for a in range(d)))
    # points are stored as barycentric coordinate tuples (exact)
    bary = [tuple(Fr(int(a == i)) for a in range(d + 1)) for i in range(d + 1)]
    cells = [tuple(range(d + 1))]
    for _ in range(steps):
        if rng.random() < 0.5:   # insert a point in the interior of a random cell
            c = rng.choice(cells)
            w = [rand_frac() for _ in c]
            s = sum(w)
            p = tuple(sum(w[k] / s * bary[c[k]][a] for k in range(d + 1)) for a in range(d + 1))
            bary.append(p)
            v = len(bary) - 1
            cells.remove(c)
            cells += [c[:k] + (v,) + c[k + 1:] for k in range(d + 1)]
        else:                    # subdivide a random edge (splits every cell containing it)
            c = rng.choice(cells)
            a, b = rng.sample(c, 2)
            lam = rand_frac()
            p = tuple(lam * bary[a][i] + (1 - lam) * bary[b][i] for i in range(d + 1))
            bary.append(p)
            v = len(bary) - 1
            new = []
            for c2 in cells:
                if a in c2 and b in c2:
                    new.append(tuple(v if x == a else x for x in c2))
                    new.append(tuple(v if x == b else x for x in c2))
                else:
                    new.append(c2)
            cells = new
    pts = [tuple(sum(bb[i] * corners[i][a] for i in range(d + 1)) for a in range(d)) for bb in bary]
    return corners, bary, pts, cells


def run(d, steps, trials):
    for _ in range(trials):
        corners, bary, pts, cells = build(d, steps)
        X0 = [[corners[i + 1][a] - corners[0][a] for i in range(d)] for a in range(d)]
        vol_d_fact = abs(det(X0))                       # d! vol(Delta)
        D = max(dist([float(x) for x in u], [float(x) for x in w]) for u in corners for w in corners)
        lab = {}
        for v, bb in enumerate(bary):
            supp = [i for i in range(d + 1) if bb[i] > 0]
            lab[v] = rng.choice(supp)
        total = [Fr(0)] * (d + 1)
        lhs = [0.0] * (d + 1)
        for c in cells:
            Xc = [[pts[c[i + 1]][a] - pts[c[0]][a] for i in range(d)] for a in range(d)]
            sg = 1 if det(Xc) > 0 else -1
            assert det(Xc) != 0
            Y = [[corners[lab[c[i + 1]]][a] - corners[lab[c[0]]][a] for i in range(d)] for a in range(d)]
            L = len({lab[v] for v in c})
            diam = max(dist([float(x) for x in pts[u]], [float(x) for x in pts[w]]) for u in c for w in c)
            for r in range(d + 1):
                coef = 0
                for S in combinations(range(d), r):
                    M = [[Y[a][i] if i in S else Xc[a][i] for i in range(d)] for a in range(d)]
                    coef += det(M)
                coef *= sg
                if L <= r:
                    assert coef == 0
                else:
                    lhs[r] += diam ** (d - r)
                total[r] += coef
        assert total == [comb(d, r) * vol_d_fact for r in range(d + 1)], (total, vol_d_fact)
        for r in range(d + 1):           # r = j-1
            assert lhs[r] >= float(vol_d_fact) / D ** r * (1 - 1e-12), (r, lhs[r])
    return trials


n = 0
n += run(1, 12, 40)
n += run(2, 25, 40)
n += run(3, 18, 15)
print(f"{n} irregular triangulations (d=1,2,3): identity, vanishing and diameter bound all hold")


# (3) regular grid, first-choice labelling: count cells with >= j colours
def grid_counts(d, q):
    cnt = [0] * (d + 2)
    for b in product(range(q), repeat=d):
        if tuple(sorted(b)) != b:
            continue
        for perm in permutations(range(d)):
            v = list(b)
            V = [tuple(b)]
            for i in perm:
                v[i] += 1
                V.append(tuple(v))
            if not all(tuple(sorted(t)) == t for t in V):
                continue
            labels = set()
            for y in V:
                z = (0,) + y + (q,)
                labels.add(min(i for i in range(d + 1) if z[i] < z[i + 1]))
            for j in range(1, len(labels) + 1):
                cnt[j] += 1
    return cnt


for d in (2, 3):
    for q in (4, 8, 16):
        c = grid_counts(d, q)
        print(f"k={d+1}, q={q}: cells with >= j colours (j=1..{d+1}):", c[1:],
              " ratios to q^(k-j):", [round(c[j] / q ** (d + 1 - j), 3) for j in range(1, d + 2)])
