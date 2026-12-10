"""SANITY-ONLY exact instance of the first-contact proposition (20-first-contact-obstruction.md).

The proposition is proved by hand; this script fixes explicit rational values for the five
coordinates the proof leaves free and checks every claim with exact arithmetic:
  * at t = 0 the only coplanar quadruple is the four contact points, and no three points
    are collinear (so for all sufficiently small t != 0 the input is in general position);
    the contact determinant is 2t exactly; at t = +-1/1000 the input is in general position;
  * at t = +1/1000 the two group hulls are disjoint, at t = -1/1000 they intersect
    (exact test valid in general position: disjoint iff a plane through three of the
    points weakly separates the groups);
  * of the 16 ways to redistribute only the four contact points between the two groups,
    the only one giving two groups of five with three colors each is the original one.
Standard library only.  Usage: python3 check-first-contact-example.py
"""
from fractions import Fraction as F
from itertools import combinations, product

ZERO = (0, 0, 0)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def orient(a, b, c, x):
    n = cross(sub(b, a), sub(c, a))
    return sum(p * q for p, q in zip(n, sub(x, a)))


def config(t):
    # name: (position, color, original group)
    return {
        'A1': ((-1, 0, 0), 'A', 1), 'A2': ((1, 0, t), 'A', 1),        # contact A points
        'B2': ((0, -1, 0), 'B', 2), 'C2': ((0, 1, 0), 'C', 2),        # contact minor points
        'A3': ((0, 0, 1), 'A', 1),
        'B1': ((4, -1, 3), 'B', 1), 'C1': ((-3, 4, 4), 'C', 1),        # free, strict upper halfspace
        'A4': ((4, 4, -1), 'A', 2), 'A5': ((-3, -4, -3), 'A', 2), 'A6': ((3, -4, -1), 'A', 2),  # free, lower
    }


def general_position(P, allowed_zero=()):
    names = sorted(P)
    for a, b, c in combinations(names, 3):
        if cross(sub(P[b], P[a]), sub(P[c], P[a])) == ZERO:
            return False
    for q in combinations(names, 4):
        if orient(*(P[v] for v in q)) == 0 and frozenset(q) not in allowed_zero:
            return False
    return True


def disjoint(P, G, H):
    for a, b, c in combinations(G + H, 3):
        sg = [orient(P[a], P[b], P[c], P[v]) for v in G]
        sh = [orient(P[a], P[b], P[c], P[v]) for v in H]
        if (min(sg) >= 0 and max(sh) <= 0) or (max(sg) <= 0 and min(sh) >= 0):
            return True
    return False


def main():
    contact = frozenset({'A1', 'A2', 'B2', 'C2'})
    C0 = config(0)
    P0 = {v: p for v, (p, _, _) in C0.items()}
    assert general_position(P0, allowed_zero={contact})
    assert orient(*(P0[v] for v in sorted(contact))) == 0
    for t in (F(1, 1000), F(-1, 1000), F(7)):
        Pt = {v: p for v, (p, _, _) in config(t).items()}
        d = orient(Pt['A1'], Pt['A2'], Pt['B2'], Pt['C2'])
        assert abs(d) == abs(2 * t)
    for t, expect in ((F(1, 1000), True), (F(-1, 1000), False)):
        Ct = config(t)
        Pt = {v: p for v, (p, _, _) in Ct.items()}
        assert general_position(Pt)
        G1 = [v for v in Ct if Ct[v][2] == 1]
        G2 = [v for v in Ct if Ct[v][2] == 2]
        assert disjoint(Pt, G1, G2) is expect
    fixed1 = [v for v in C0 if C0[v][2] == 1 and v not in contact]
    fixed2 = [v for v in C0 if C0[v][2] == 2 and v not in contact]
    valid = []
    for sides in product((1, 2), repeat=4):
        G1 = fixed1 + [v for v, s in zip(sorted(contact), sides) if s == 1]
        G2 = fixed2 + [v for v, s in zip(sorted(contact), sides) if s == 2]
        if all(len(G) == 5 and len({C0[v][1] for v in G}) == 3 for G in (G1, G2)):
            valid.append(dict(zip(sorted(contact), sides)))
    assert valid == [{'A1': 1, 'A2': 1, 'B2': 2, 'C2': 2}], valid
    print('first-contact example verified: unique contact quadruple at t=0, disjoint at t=+1/1000,'
          ' intersecting at t=-1/1000, contact-only reassignment forced')


if __name__ == '__main__':
    main()
