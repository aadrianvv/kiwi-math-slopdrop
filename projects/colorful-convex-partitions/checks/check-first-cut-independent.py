"""Independent re-check (verification campaign, 2026-12) of the no-feasible-first-cut
certificates in 04-no-binary-first-cut.md and 06-three-group-obstruction-and-dimension-lift.md.

Reads only the coordinate lists and groupings from the two bundled replays and re-derives
every conclusion with separately written integer code:

 * general position: every 3 points non-collinear and every 4 points non-coplanar;
 * the displayed groupings are partitions into 3-colorful groups of size 5 with pairwise
   disjoint hulls (weak separator through three points + general position);
 * no feasible first cut, using the GENERAL count criterion of Holmsen-Kyncl-Valculescu
   Lemma 4 on both sides (sum_c min(stock_c, q) >= 3q for a side meant for q groups of
   size 5 in R^3), not the specialised "3q A points, minors <= q" test of the replays:
     - 15-point instance: subset-first. Every 5-set and every 10-set that passes the count
       criterion (with complement passing too) is tested for strict linear separability
       from its complement by the exact criterion "some plane through three of the 15
       points has the set on one closed side and the complement on the other" (valid in
       general position, see the cone argument in 04);
     - 40-point instance: plane-first. All planes through three points, all 8 assignments
       of the three boundary points, both sides tested with the general criterion.
Standard library only.  Usage: python3 check-first-cut-independent.py
"""
import importlib.util
import pathlib
from itertools import combinations

HERE = pathlib.Path(__file__).resolve().parent


def load(name):
    spec = importlib.util.spec_from_file_location(name.replace('-', '_'), HERE / name)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def orient(a, b, c, x):
    u = [b[i] - a[i] for i in range(3)]
    v = [c[i] - a[i] for i in range(3)]
    w = [x[i] - a[i] for i in range(3)]
    return (u[0] * (v[1] * w[2] - v[2] * w[1]) - u[1] * (v[0] * w[2] - v[2] * w[0])
            + u[2] * (v[0] * w[1] - v[1] * w[0]))


def general_position(X):
    for a, b, c in combinations(X, 3):
        u = [b[i] - a[i] for i in range(3)]
        v = [c[i] - a[i] for i in range(3)]
        if u[1] * v[2] - u[2] * v[1] == 0 and u[2] * v[0] - u[0] * v[2] == 0 and u[0] * v[1] - u[1] * v[0] == 0:
            return False
    return all(orient(a, b, c, x) for a, b, c, x in combinations(X, 4))


def weakly_separable(X, S, T):
    for a, b, c in combinations(range(len(X)), 3):
        sS = [orient(X[a], X[b], X[c], X[i]) for i in S]
        sT = [orient(X[a], X[b], X[c], X[i]) for i in T]
        if (min(sS) >= 0 and max(sT) <= 0) or (max(sS) <= 0 and min(sT) >= 0):
            return True
    return False


def feasible(counts, q, d=3):
    return sum(min(c, q) for c in counts) >= d * q


def side_counts(side, col, m):
    out = [0] * m
    for i in side:
        out[col[i]] += 1
    return out


def check_groups(X, col, groups, k=5, d=3):
    assert sorted(i for g in groups for i in g) == list(range(len(X)))
    assert all(len(g) == k and len({col[i] for i in g}) >= d for g in groups)
    assert all(weakly_separable(X, list(g), list(h)) for g, h in combinations(groups, 2))


def three_group():
    mod = load('colorful-three-nonhierarchical-minimal-replay-2026-12-05.py')
    X, col = mod.POINTS, [0] * 9 + [1] * 2 + [2] * 2 + [3] * 2
    assert general_position(X)
    check_groups(X, col, mod.GROUPS)
    n, tested = 3, 0
    for q in (1, 2):
        for S in combinations(range(15), 5 * q):
            T = [i for i in range(15) if i not in S]
            if not (feasible(side_counts(S, col, 4), q) and feasible(side_counts(T, col, 4), n - q)):
                continue
            tested += 1
            # strict separability <=> weak separability through three points (general position)
            assert not weakly_separable(X, list(S), T), ('feasible cut', S)
    return tested


def eight_group():
    mod = load('colorful-eight-nonhierarchical-exact-replay-2026-12-05.py')
    reg = load('colorful-eight-regular-exact-replay-2026-12-05.py')
    X, col = mod.POINTS, [0] * 24 + [1] * 6 + [2] * 5 + [3] * 5
    assert X == reg.POINTS and general_position(X)
    check_groups(X, col, mod.GROUPS)
    check_groups(X, col, reg.GROUPS)
    n, N, patterns = 8, len(X), set()
    for a, b, c in combinations(range(N), 3):
        pos = frozenset(i for i in range(N) if i not in (a, b, c) and orient(X[a], X[b], X[c], X[i]) > 0)
        for bits in range(8):
            S = pos | {v for e, v in enumerate((a, b, c)) if bits >> e & 1}
            if len(S) % 5 or not 0 < len(S) < N:
                continue
            q = len(S) // 5
            T = [i for i in range(N) if i not in S]
            patterns.add(S)
            assert not (feasible(side_counts(S, col, 4), q) and feasible(side_counts(T, col, 4), n - q)), ('feasible cut', sorted(S))
    return len(patterns)


if __name__ == '__main__':
    t = three_group()
    print(f'15-point instance: general position, groups valid, {t} count-feasible side sets, none separable')
    p = eight_group()
    print(f'40-point instance: general position, both groupings valid, {p} plane-cut side patterns of size divisible by 5, none feasible')
