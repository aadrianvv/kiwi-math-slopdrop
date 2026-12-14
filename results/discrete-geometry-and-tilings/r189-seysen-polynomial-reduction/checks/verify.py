"""Exact rational replay for the shear construction in ../SHEARS.md.

Requires Python 3 with SymPy. Constructs the integer right multiplier by
recomputing the whole product (rather than expanding coefficients) at
every step. Checks each offset for integrality and preservation of earlier offsets.
"""
from itertools import product
from random import Random

import sympy as S


def check(U):
    n = U.rows
    I = S.eye(n)
    V = U.inv()
    M, L, N, R = [S.zeros(n) for _ in range(4)]

    def candidates():
        A = (I+L)*M*(I-L)
        B = (I+R)*N*(I-R)
        return A, B, (I+A)*(I+B)

    def get(i):
        # Zero-based i; return matrix for the M+N and L+R entry there.
        return (N, L) if i % 2 else (M, R)

    for h in range(1, n):
        F = V*candidates()[-1]
        if h % 2:
            for i in range(n-h):
                H, _ = get(i)
                x = -F[i, i+h]
                H[i, i+h] = x - S.floor(x) + int(h == 1)
        else:
            z = S.Integer(0)
            for i in range(n-h):
                P, _ = get(i)
                Q, _ = get(i+h-1)
                _, H = get(i+1)
                val = F[i, i+h] + Q[i+h-1, i+h]*z
                z = (val - S.floor(val)) / P[i, i+1]
                assert 0 <= z < 1
                H[i+1, i+h] = z
        G = V*candidates()[-1]
        assert all(G[i, i+h].is_Integer for i in range(n-h))
        assert all(G[i, j] == F[i, j] for i in range(n)
                   for j in range(i, min(i+h, n)))

    A, B, W = candidates()
    Z = V*W
    assert all(x.is_Integer for x in Z)
    assert Z.is_upper and Z.det() == 1 and U*Z == W
    assert A*A == B*B == S.zeros(n)
    assert W.inv() == (I-B)*(I-A)
    assert max(abs(x) for X in [W, W.inv()] for x in X) <= 2*(n+1)**5


def main():
    count = 0
    for n in range(1, 5):
        for data in product([0, S.Rational(-1, 2)], repeat=n*(n-1)//2):
            U = S.eye(n)
            for (i, j), x in zip(((i, j) for i in range(n)
                                  for j in range(i+1, n)), data):
                U[i, j] = x
            check(U)
            count += 1
    rng = Random(235235)
    for n in range(2, 17):
        for rep in range(4):
            U = S.eye(n)
            for i in range(n):
                for j in range(i+1, n):
                    U[i, j] = S.Rational(rng.randrange(-500, 501),
                                         rng.choice([1, 2, 7, 11, 19]))
            check(U)
            count += 1
    print("exact right multipliers verified:", count)


if __name__ == "__main__":
    main()
