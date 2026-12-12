"""Finite witness, growth interval and small independent tests. Python 3.10+."""
from collections import Counter
from fractions import Fraction
from itertools import product


def reflections(n, cuts):
    out = []
    start = 0
    for end in (*cuts, n):
        out.extend(range(end - 1, start - 1, -1))
        start = end
    return out


def cycles(perm):
    seen = set()
    k = 0
    for j in range(len(perm)):
        if j not in seen:
            k += 1
            while j not in seen:
                seen.add(j)
                j = perm[j]
    return k


def index(n, a, b):
    top, bottom = reflections(n, a), reflections(n, b)
    return cycles([top[i] for i in bottom])


def atoms(limit):
    # First cut at 1. Every subsequent cut has its row forced by parity.
    counts = [0] * (limit + 1)

    def visit(a, b, last):
        if index(last + 1, a, b) == 1:
            counts[last] += 1
        for j in range(last + 2, limit + 1):
            if j % 2:
                visit(a + (j,), b, j)
            else:
                visit(a, b + (j,), j)
    visit((1,), (), 1)
    return counts


def growth():
    p = atoms(30)
    print("p[1..30]", p[1:])
    assert p[:19] == [0, 1, 0, 0, 1, 0, 3, 0, 4, 2, 13, 4, 14, 14, 49, 30, 73, 58, 181]
    assert sum(c * Fraction(15, 26)**j for j, c in enumerate(p[:19])) > 1
    assert sum(c * Fraction(500, 661)**(2*j) for j, c in enumerate(p)) > 1
    q = Fraction(50, 67)**2
    fib = [0, 1]
    for _ in range(28):
        fib.append(fib[-1] + fib[-2])
    tail = q**31 * (fib[29] + q * fib[28]) / (1 - q - q*q)
    assert sum(c * q**j for j, c in enumerate(p)) + tail < 1
    print("Certified 1.322 < growth < 1.34")


def cuts(n):
    for w in product((False, True), repeat=n - 1):
        yield tuple(j for j, v in enumerate(w, 1) if v)


def small_seaweeds(limit=8):
    # Bivariate multiplication and shift of truncated series, keyed by size
    # (or size minus one) and index minus one.
    def mul(f, g, dx=0, dy=0, scale=1):
        out = Counter()
        for (i, j), c in f.items():
            for (u, v), d in g.items():
                if i + u + dx <= limit:
                    out[i + u + dx, j + v + dy] += scale*c*d
        return out
    h, f, p, all_pairs = (Counter() for _ in range(4))
    for n in range(1, limit + 1):
        for a, b in product(cuts(n), repeat=2):
            k = index(n, a, b) - 1
            all_pairs[n, k] += 1
            if any(abs(i-j) <= 1 for i in a for j in b):
                continue
            h[n, k] += 1
            if 1 in a:
                f[n-1, k] += 1
                if n-1 in a+b:
                    p[n-1, k] += 1
    d = Counter({(0, 0): 1})
    for _ in range(limit):
        d = Counter({(0, 0): 1}) + mul(d, p)
    indecomp = h + mul(mul(f, f), d, dx=1, scale=2)
    result = Counter()
    for _ in range(limit):
        result = indecomp + mul(result, indecomp, dy=1)
    assert result == all_pairs
    if limit >= 5:
        assert [indecomp[n, 0] for n in range(1, 6)] == [1, 2, 6, 14, 34]
    for n in range(2, limit + 1):
        assert indecomp[n, n - 2] == 2  # defect one
        assert all(all_pairs[n, j]**2 > all_pairs[n, j-1]*all_pairs[n, j+1]
                   for j in range(1, n-1))
    print("All indices verified through size", limit)


def small_cycles(limit=13):
    # Equalization, checking the proposed two sizes against direct enumeration.
    expected, actual = Counter(), Counter()
    for n in range(1, limit + 1):
        for cut in cuts(n):
            perm = [n-1-i for i in reflections(n, cut)]
            if cycles(perm) == 1:
                actual[n, (n == 1 or n-1 in cut)] += 1
        if n == 1:
            expected[1, True] += 1
            expected[2, True] += 1
            continue
        for a, b in product(cuts(min(n, limit - n + 1)), repeat=2):
            t = n - max(a + b, default=0)
            if 2*n - t > limit or set(a).intersection(b):
                continue
            if index(n, a, b) == 1:
                for size in (2*n, 2*n - t):
                    if size <= limit:
                        expected[size, 1 in b] += 1
    assert expected == actual
    print("Cyclic and last-singleton counts verified through size", limit)


if __name__ == "__main__":
    growth()
    small_seaweeds()
    small_cycles()
