"""Finite consistency checks for the Ehrhart draft. Requires SymPy."""
from math import comb, gcd
from sympy import Matrix, Poly, Rational, bernoulli, binomial, divisors, expand_func, symbols

L = symbols("L")


def count(n, i, U, P, q, k):
    """Count directly by y, without the complement used in the proof."""
    t = U * k
    return sum(comb(t - (P*y + q - 1)//q + n, n) * (k + 1 + q*t - P*y)**i
               for y in range(t*q//P + 1))


def predicted(n, p, U, plus):
    shift = n if plus else n - 1
    sign = 1 if plus else -1
    A = Poly(sign * expand_func(binomial(L + shift, n)), L)
    return [-sum(A.nth(j) * (p*U)**j * bernoulli(j+1, Rational(r, p))/(j+1)
                 for j in range(n+1)) for r in range(p)]


def slices():
    tested = 0
    for n in range(1, 5):
        for i in range(3):
            d = n + 1 + i
            for p in (2, 3, 5, 6, 8):
                for U in (1, 3):
                    P = p*U
                    for plus, q in ((True, 1), (False, P-1)):
                        F = predicted(n, p, U, plus)
                        for r in range(p):
                            ks = [p*j+r for j in range(d+1)]
                            values = Matrix([count(n, i, U, P, q, k) for k in ks])
                            coeff = Matrix([[k**j for j in range(d+1)] for k in ks]).inv()*values
                            if r == 0:
                                ref = coeff
                            assert coeff[i] - ref[i] == F[r] - F[0]
                            assert coeff[i+1:] == ref[i+1:]
                            tested += 1
    print(tested, "residue polynomials agree in all claimed degrees")


def ranks():
    for m in range(2, 31):
        rows = []
        for p in divisors(m)[1:]:
            for a in range(1, p):
                if gcd(a, p) == 1:
                    # Clear denominators after subtracting the value at zero.
                    residues = [(a*r) % p for r in range(1, m)]
                    rows.append(residues)
                    rows.append([x*(x-p) for x in residues])
        assert Matrix(rows).to_DM().rank() == m - 1
    print("full rational ranks for periods 2 through 30")


if __name__ == "__main__":
    slices()
    ranks()
