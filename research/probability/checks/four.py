"""Common-zero exclusions for the spacing-four argument. Requires SymPy."""

from sympy import Poly, ZZ, symbols


def replay(n, s):
    x = Poly(symbols("x"), domain=ZZ)
    zero = x - x
    forced = []
    count = 0
    limit = (25 if n == 9 else 18)*n + 4
    for i in range(limit):
        digit = int(any(i >= k and (i-k) % 4 == 0 for k in (0, n, s, n+s)))
        left = forced[i-4] if i >= 4 else zero
        right = forced[i-n] if i >= n else zero
        if i > 3*n+4:
            g = left.gcd(right)
            assert not g.is_zero, (n, s, i)
            if g.length() > 1:
                while g.eval(0) == 0:
                    g = g.exquo(x)
                while g.eval(1) == 0:
                    g = g.exquo(x - 1)
                assert g.count_roots(0, 1) == 0, (n, s, i, g)
            count += 1
        forced.append(digit - x*left - right)
    return count


if __name__ == "__main__":
    total = sum(replay(n, s) for n in range(9, 40, 2) for s in range(2, 2*n+5, 4))
    print("Spacing 4, common-zero tests passed:", total)
