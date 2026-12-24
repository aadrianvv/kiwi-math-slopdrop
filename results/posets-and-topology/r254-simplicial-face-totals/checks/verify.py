#!/usr/bin/env python3
"""Check the transfer identity against exact bipartite graph enumeration.

No external packages. The graph-side enumerator only processes adjacency
bitmasks; it has no knowledge of the transfer-matrix calculation.
"""

from itertools import product
from math import comb, prod


def graph(forms):
    """For each left vertex return the bitmask of its right neighbors."""
    n = len(forms[0])
    m = len(forms)
    symbols = list(product(range(n), range(2), range(2)))
    q = len(symbols)
    left = 2 * n + q * (m + 1)
    right_neighbors = [0] * left
    num_right = 0

    # Construct by visiting each ordered pair of endpoints and decoding
    # the only possible controlling label, not by using row sums.
    for j in range(m + 1):
        for u, (c, d, e) in enumerate(symbols):
            for v, (C, D, E) in enumerate(symbols):
                if j == m and d != D:
                    continue
                new = 1 << num_right
                num_right += 1
                if j != m:
                    i = (C - c) % n
                    coeff = forms[j][i]
                    a = d ^ D ^ (coeff < 0) if coeff else e ^ E
                    right_neighbors[2 * i + (1 - a)] |= new
                for pos, chosen in ((j, u), ((j + 1) % (m + 1), v)):
                    for h in range(q):
                        if h != chosen:
                            right_neighbors[2 * n + q * pos + h] |= new
    return right_neighbors, num_right


def direct_polynomial(neighbors, right):
    """Enumerate left subsets, merging equal unions of right neighborhoods.

    The value at each key is a polynomial in the selected left cardinality,
    packed in base 2^(left+1). The final polynomial is evaluated at base
    2^(N+1), which uniquely determines every coefficient without carries.
    """
    left = len(neighbors)
    width = left + 1
    pending = [0] * (left + 1)
    for i in reversed(range(left)):
        pending[i] = pending[i + 1] | neighbors[i]
    counts = {(0, 0): 1}
    peak = 1
    for i, nbr in enumerate(neighbors):
        new = {}
        # A right vertex with no unprocessed neighbors can be forgotten:
        # only the count of such vertices that were forbidden matters.
        remain = pending[i + 1]
        for (blocked, old), coefficient in counts.items():
            for updated, value in ((blocked, coefficient),
                                   (blocked | nbr, coefficient << width)):
                mask = updated & remain
                dest = (mask, old + (updated ^ mask).bit_count())
                new[dest] = new.get(dest, 0) + value
        counts = new
        peak = max(peak, len(counts))
        if peak > 800000:
            raise RuntimeError('Test too large for the small replay.')
    by_free = [0] * (right + 1)
    for (blocked, old), coefficient in counts.items():
        assert blocked == 0
        by_free[right - old] += coefficient

    N = left + right
    coefficients = [0] * (N + 1)
    modulus = 1 << width
    for free, packed in enumerate(by_free):
        if not packed:
            continue
        binomial = [comb(free, j) for j in range(free + 1)]
        for i in range(left + 1):
            packed, number = divmod(packed, modulus)
            if number:
                for j, b in enumerate(binomial):
                    coefficients[i + j] += number * b
        assert packed == 0
    return sum(c << (i * (N + 1)) for i, c in enumerate(coefficients)), peak


def multiply(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def baseline(n, m, x):
    q = 4 * n
    t = 1 + x
    R = t**q - 1 - q * x

    def B(z):
        return [[t**(2 * q * z), q * x * t**(2 * z), R],
                [t**(2 * z), x * (q + 2 * z * x), R],
                [1, q * x, R]]

    answer = 0
    for r in range(2 * n + 1):
        mat = B(n)
        step = B(2 * n - r)
        for _ in range(m):
            mat = multiply(step, mat)
        answer += comb(2 * n, r) * x**r * sum(mat[i][i] for i in range(3))
    return answer


def correction(forms, x):
    """Also valid if repeated singleton factors are absent."""
    n, m = len(forms[0]), len(forms)
    total = 0
    for literals in product(range(2), repeat=2 * n):
        y = [literals[2 * i] - literals[2 * i + 1] for i in range(n)]
        weight = prod(sum(t * s for t, s in zip(row, y)) for row in forms)
        total += weight * x**sum(literals)
    return 2 * n * 2**m * x**(2 * (m + 1)) * total


def cases():
    for a, b in product((-1, 0, 1), repeat=2):
        yield [(a,), (b,)]
    for a, b in [((1, 1), (1, 1)), ((1, -1), (-1, 1)),
                 ((1, 1), (1, -1)), ((1, 0), (0, 1))]:
        yield [a, b]
    yield [(1, 0), (1, 0), (0, 1), (0, 1)]
    yield [(1, 0), (-1, 0), (0, 1), (0, 1)]
    yield [(1, 0), (0, 0), (0, 1), (0, 1)]
    yield [(1, 0), (1, 0), (0, 1), (0, 1), (1, 1), (1, 1)]


def run():
    cache = {}
    tested = 0
    for forms in cases():
        n, m = len(forms[0]), len(forms)
        adjacency, right_size = graph(forms)
        N = len(adjacency) + right_size
        assert right_size == 4 * n * (4 * n * m + 2 * n)
        x = 1 << (N + 1)
        if (n, m) not in cache:
            cache[n, m] = baseline(n, m, x)
        actual, peak = direct_polynomial(adjacency, right_size)
        expected = cache[n, m] + correction(forms, x)
        assert actual == expected, forms
        if m >= 2 * n and (n == 1 or m >= 4):
            signed = sum(prod(sum(t * s for t, s in zip(row, y)) for row in forms)
                         for y in product((-1, 1), repeat=n))
            delta = 2 * n * 2**m * signed
            k = n + 2 * (m + 1)
            assert actual - cache[n, m] == delta * x**k
            print(f'N={N}, states={peak}, discrepancy={delta} x^{k}', flush=True)
        else:
            print(f'N={N}, states={peak}, general transfer identity', flush=True)
        tested += 1
    print('Checks passed:', tested)


if __name__ == '__main__':
    run()
