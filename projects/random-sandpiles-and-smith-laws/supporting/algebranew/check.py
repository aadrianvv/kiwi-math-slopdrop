"""Finite checks for Sections 3 and 5, using only the standard library."""
from fractions import Fraction
from itertools import product
from math import prod


def check_patterns(moduli, degree_modulus):
    # Enumerate paired group characters at each label simultaneously.
    # After removing a common degree character, the equations with label
    # zero force the other degree characters from the group characters.
    labels = list(product(*(range(m) for m in moduli)))
    m = len(labels)
    scale = max(*moduli, degree_modulus)
    step = scale // degree_modulus

    def pairing(phi, i, j):
        return sum(x * (a - b) * (scale // modulus)
                   for x, a, b, modulus in zip(labels[phi], labels[i],
                                               labels[j], moduli)) % scale

    table = [[[pairing(phi, i, j) for j in range(m)] for i in range(m)]
             for phi in range(m)]
    constant = all_patterns = 0

    def visit(assigned):
        nonlocal constant, all_patterns
        i = len(assigned)
        if i == m:
            constant += all(u == 0 for _, _, u in assigned)
            all_patterns += 1
            return
        for phi, psi in product(range(m), repeat=2):
            u = (table[assigned[0][1]][i][0] - table[phi][i][0]) % scale if i else 0
            if u % step:
                continue
            if all((table[phi][i][j] - table[y][i][j] + u - v) % scale == 0
                   and (table[x][j][i] - table[psi][j][i] + v - u) % scale == 0
                   for j, (x, y, v) in enumerate(assigned)):
                visit(assigned + [(phi, psi, u)])

    visit([])
    wedge = prod(min(a, b) for i, a in enumerate(moduli) for b in moduli[:i])
    expected = m * 2 ** len(moduli) * wedge
    assert constant == expected
    print(moduli, degree_modulus, "normalized patterns", all_patterns, "constant", constant)


def check_recursion():
    q = Fraction(1, 2)
    previous = Fraction(1)
    for t in range(1, 51):
        value = (-1)**t * q**(t*(t-1)//2) / prod(1-q**j for j in range(1, t+1))
        assert value == q**t * value - q**(t-1) * previous
        previous = value


if __name__ == "__main__":
    for groups in ((2,), (4,), (2, 2), (8,), (2, 4)):
        for modulus in (2, 4, 8):
            check_patterns(groups, modulus)
    check_recursion()
