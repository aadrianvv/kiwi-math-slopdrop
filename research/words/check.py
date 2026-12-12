"""Finite checks for the border-atom draft. Standard library only."""
from collections import Counter
from decimal import Decimal, localcontext
from itertools import product


def borders(w):
    return tuple(i for i in range(1, len(w)) if w[:i] == w[-i:])


def coeff(q, S, n):
    """[z^n]D."""
    b = max(S, default=0)
    return int(b - n in S) if n < b else q**(n-b)


def check(q, length):
    """Direct counts compared with the convolution in (1)."""
    tested = 0
    types = {(): 1}
    counts = [Counter()]
    for n in range(1, length + 1):
        counts.append(Counter(borders(w) for w in product(range(q), repeat=n)))
        assert set(counts[-1]) <= types.keys()
        for S, M in types.items():
            b = max(S, default=0)
            k = n - b
            expected = M * coeff(q, S, k)
            for i in range(1, k // 2 + 1):
                expected -= counts[b+i][S] * coeff(q, S, k-2*i)
            assert counts[n][S] == expected, (q, n, S)
            tested += 1
        types.update({S + (n,): m for S, m in counts[n].items()})
    print(f"q={q}, n <= {length}, {tested} coefficient checks")


def atom(q, S, M):
    b = max(S, default=0)
    x = Decimal(q)**-2
    g, factor = Decimal(0), Decimal(1)
    for _ in range(8):
        D = sum(x**(b-k) for k in S) + x**b / (1 - q*x)
        g += factor * (D - 1)
        factor *= -D
        x *= x
    return M * (1-g) * Decimal(q)**(-2*b)


if __name__ == "__main__":
    check(2, 14)
    check(3, 10)
    check(4, 8)
    # Holub and Shallit, §5. Compare to the last printed decimal.
    with localcontext() as ctx:
        ctx.prec = 55
        for b, value in [(0, "0.26778684021788911238"),
                         (1, "0.30042007151830329926"),
                         (2, "0.19891874779036456415"),
                         (3, "0.11216079483159432642"),
                         (5, "0.03044609816129782975"),
                         (10, "0.00097577734413168807")]:
            types = Counter(borders(w) + ((b,) if b else ())
                            for w in product(range(2), repeat=b))
            mass = sum(atom(2, S, m) for S, m in types.items())
            assert abs(mass-Decimal(value)) < Decimal("1e-20")
            print(f"lambda_2({b}) = {mass:.24f}")
