"""Exact common-zero test for the bounded range in trinomials.md (SymPy)."""

from sympy import Poly, ZZ, symbols


def replay(b, n):
    x = Poly(symbols("x"), domain=ZZ)
    zero = x - x
    last = n if b == 2 else 2*n + b
    forced = []
    count = 0
    for i in range(15*n + b):
        digit = int(i % b == 0 or
                    (i >= n and (i-n) % b == 0) or
                    (b == 3 and i >= last and (i-last) % b == 0))
        left = forced[i-b] if i >= b else zero
        right = forced[i-n] if i >= n else zero
        if i > last:
            g = left.gcd(right)
            assert not g.is_zero, (b, n, i)
            if g.length() > 1:
                while g.eval(0) == 0:
                    g = g.exquo(x)
                while g.eval(1) == 0:
                    g = g.exquo(x - 1)
                assert g.count_roots(0, 1) == 0, (b, n, i, g)
            count += 1
        forced.append(digit - x*left - right)
    return count


if __name__ == "__main__":
    for spacing in (2, 3):
        total = sum(replay(spacing, n) for n in range(2*spacing+1, 20*spacing)
                    if n % spacing)
        print(f"Spacing {spacing}, common-zero tests passed: {total}")
