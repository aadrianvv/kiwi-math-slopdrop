"""SANITY-ONLY check for Wave 1.1 (local h*-polynomial of wide lattice polytopes).

Independent of the proof: computes l*(P;t) from the Katz-Stapledon / Stanley definition
    l*(P;t) = sum_{Q face of P, incl. empty} (-1)^{dim P - dim Q} h*(Q;t) g([Q,P]^*;t)
for two families where all the g-polynomials are explicit:
  * m*Delta_d (simplex: every interval is Boolean, so g = 1),
  * m*[0,1]^d (cube: [Q,P] Boolean for Q nonempty; [emptyset,P]^* is the face lattice of the
    d-cross-polytope, whose toric g equals its simplicial g-vector).
It checks (i) the box-count formula of PROOF.md Section 3 against the definition for simplices,
(ii) the coefficientwise convergence l*/V -> A_d/d! with error O(1/m) (m = lattice width),
(iii) positivity of l*_1..l*_d and d distinct real roots (0 simple, d-1 negative) for large m.
Pure standard library + sympy (for root counting)."""
from fractions import Fraction as Fr
from math import comb, factorial
import sympy

t = sympy.symbols('t')

def hstar_from_ehr(ehr, j):
    """h*-polynomial (list of Fractions, degree <= j) of a j-dim lattice polytope with Ehrhart fn ehr."""
    return [sum((-1) ** (i - l) * comb(j + 1, i - l) * ehr(l) for l in range(i + 1)) for i in range(j + 1)]

def padd(a, b, s=1):
    n = max(len(a), len(b))
    a = a + [0] * (n - len(a)); b = b + [0] * (n - len(b))
    return [x + s * y for x, y in zip(a, b)]

def lstar_simplex(d, m):
    tot = [0] * (d + 1)
    for j in range(0, d + 1):
        h = hstar_from_ehr(lambda n: comb(m * n + j, j), j)
        tot = padd(tot, [comb(d + 1, j + 1) * (-1) ** (d - j) * x for x in h])
    tot = padd(tot, [(-1) ** (d + 1)])
    return tot

def lstar_cube(d, m):
    tot = [0] * (d + 1)
    for j in range(0, d + 1):
        fj = comb(d, j) * 2 ** (d - j)
        h = hstar_from_ehr(lambda n: (m * n + 1) ** j, j)
        tot = padd(tot, [fj * (-1) ** (d - j) * x for x in h])
    g = [comb(d, i) - (comb(d, i - 1) if i >= 1 else 0) for i in range(d // 2 + 1)]
    tot = padd(tot, [(-1) ** (d + 1) * x for x in g])
    return tot

def box_formula(d, m):
    return [0] + [sum((-1) ** j * comb(d + 1, j) * (comb((k - j) * m + j - 1, d) if (k - j) * m + j - 1 >= 0 else 0)
                      for j in range(k + 1)) for k in range(1, d + 1)]

def eulerian_target(d):
    return [Fr(0)] + [Fr(sum((-1) ** j * comb(d + 1, j) * (k - j) ** d for j in range(k + 1)), factorial(d)) for k in range(1, d + 1)]

def real_rooted_ok(coeffs, d):
    P = sympy.Poly(list(reversed([sympy.Integer(int(c)) for c in coeffs])), t)
    if any(c <= 0 for c in coeffs[1:d + 1]) or coeffs[0] != 0:
        return False
    Q = sympy.Poly(sympy.quo(P.as_expr(), t), t)
    return Q.degree() == d - 1 and Q.count_roots(-sympy.oo, 0) == d - 1 and sympy.gcd(Q, Q.diff()).degree() == 0

allok = True
for d in range(1, 7):
    for m in (d + 2, 2 * d + 3, 10, 40):
        assert lstar_simplex(d, m) == box_formula(d, m), (d, m)
    A = eulerian_target(d)
    for name, fn, V in (("m*simplex", lstar_simplex, lambda m: m ** d), ("m*cube", lstar_cube, lambda m: factorial(d) * m ** d)):
        errs = []
        first_rr = None
        for m in range(1, 81):
            l = fn(d, m)
            assert all(x >= 0 for x in l) and l[0] == 0, (name, d, m, l)
            err = max(abs(Fr(x, V(m)) - a) for x, a in zip(l, A))
            errs.append((m, err))
            rr = real_rooted_ok(l, d)
            if rr and first_rr is None:
                first_rr = m
            if not rr:
                first_rr = None
        scaled = max(float(e * m) for m, e in errs[9:])
        print(f"d={d} {name}: max_m>=10 of m*|l*/V - A_d/d!| = {scaled:.3f}; positive & real-rooted for all m >= {first_rr} (tested m<=80)")
        allok &= first_rr is not None
print("box formula = Stanley/KS definition for simplices (d<=6): OK")
print("ALL OK" if allok else "FAIL")
