"""SANITY-ONLY independent check for Wave 19.1 (companion effectiveness statement).

For finite abelian groups H1, H2 (products of cyclic groups) acting regularly on the vertices of
Delta_{H1} and Delta_{H2}, and G = H1 x H2 acting on P = Delta_{H1} x Delta_{H2}, compute the
equivariant series of Stapledon (arXiv:2311.17273, Def. 2.24)

    h*_N(P, rho; s^N) = det(I - s^N V) * Ehr(P, rho; s),   V = homogenised lattice representation,

character by character, and decompose every coefficient into irreducible characters.  The PROOF.md
companion claims: if exp(H1 x H2) | N, every coefficient is an actual representation (effective) and
h*_N is a polynomial.  Negative controls (N not a multiple of the exponent) are reported too.

Independent of the bundled replay_regular_simplex_product.py: general abelian groups (not only
(Z/2)^r), unequal factors, character table built from scratch, exact arithmetic over Q(zeta) avoided
by using that each value depends only on element orders (multiplicities computed in floating point
and required to be within 1e-9 of an integer).  Standard library only.
"""
from itertools import product
from math import comb, gcd, prod
import cmath


def lcm(a, b):
    return a * b // gcd(a, b)


def elements(cyc):
    return list(product(*[range(n) for n in cyc]))


def order(u, cyc):
    o = 1
    for x, n in zip(u, cyc):
        o = lcm(o, n // gcd(x, n))
    return o


def char(a, u, cyc):
    return cmath.exp(2j * cmath.pi * sum(x * y / n for x, y, n in zip(a, u, cyc)))


def series_coeffs(m1, o1, m2, o2, N, deg):
    """coefficients (in s) of det(I - s^N V)(g) * Ehr(P,rho;s)(g) up to s^deg, g of orders o1,o2."""
    # Ehr(g; s) = sum_j F1(j) F2(j) s^j, Fi(j) = #{fixed lattice points of j*Delta_{Hi}}
    def F(j, m, o):
        return comb(j // o + m // o - 1, m // o - 1) if j % o == 0 else 0
    ehr = [F(j, m1, o1) * F(j, m2, o2) for j in range(deg + 1)]
    # det(I - t V)(g) = (1 - t^{o1})^{m1/o1} (1 - t^{o2})^{m2/o2} / (1 - t), t = s^N
    num = {}
    for i in range(m1 // o1 + 1):
        for k in range(m2 // o2 + 1):
            e = i * o1 + k * o2
            num[e] = num.get(e, 0) + (-1) ** (i + k) * comb(m1 // o1, i) * comb(m2 // o2, k)
    det = {}
    run = 0
    for e in range(0, max(num) + 1):
        run += num.get(e, 0)
        if run:
            det[e] = run            # division by (1 - t): partial sums
    assert run == 0
    out = [0] * (deg + 1)
    for e, c in det.items():
        for j in range(deg + 1 - N * e):
            out[j + N * e] += c * ehr[j]
    return out


def run(cyc1, cyc2, N):
    m1, m2 = prod(cyc1), prod(cyc2)
    E1, E2 = elements(cyc1), elements(cyc2)
    expo = 1
    for n in cyc1 + cyc2:
        expo = lcm(expo, n)
    deg = N * (m1 + m2) + m1 + m2          # beyond the possible numerator degree
    cache = {}
    vals = {}
    for u in E1:
        for v in E2:
            key = (order(u, cyc1), order(v, cyc2))
            if key not in cache:
                cache[key] = series_coeffs(m1, key[0], m2, key[1], N, deg)
            vals[(u, v)] = cache[key]
    poly_ok = all(all(c == 0 for c in vals[g][deg - N:]) for g in vals)
    eff_ok = True
    for a in E1:
        for b in E2:
            for j in range(deg + 1):
                mult = sum((char(a, u, cyc1) * char(b, v, cyc2)).conjugate() * vals[(u, v)][j]
                           for u in E1 for v in E2) / (m1 * m2)
                r = round(mult.real)
                assert abs(mult - r) < 1e-9
                if r < 0:
                    eff_ok = False
    return expo, poly_ok, eff_ok


if __name__ == "__main__":
    cases = [((2,), (3,), 6), ((4,), (4,), 4), ((3,), (3,), 3), ((2, 2), (2,), 2), ((3, 3), (3,), 3),
             ((2, 2), (2, 2), 2), ((4,), (2,), 4), ((6,), (2,), 6),
             # negative controls: N not a multiple of the exponent
             ((4,), (4,), 2), ((3,), (3,), 2), ((2,), (3,), 2)]
    for c1, c2, N in cases:
        expo, poly_ok, eff_ok = run(list(c1), list(c2), N)
        tag = "exp | N" if N % expo == 0 else "exp does not divide N (control)"
        print(f"H1=Z{c1} H2=Z{c2} N={N} [{tag}]: numerator polynomial: {poly_ok}; all coefficients effective: {eff_ok}")
        if N % expo == 0:
            assert poly_ok and eff_ok
    print("COMPANION CLAIM CONFIRMED ON ALL exp|N CASES")
