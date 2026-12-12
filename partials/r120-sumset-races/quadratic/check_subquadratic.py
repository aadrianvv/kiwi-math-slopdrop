"""Finite checks for subquadratic.md, using Python 3 and NumPy.

The examples shrink the geometric parameters and insert a few masks by
hand. These check the algebra and interactions, not the asymptotic packing
or all possible requests. No inputs or network access are needed.
"""

from itertools import product

import numpy as np


def check_intervals():
    # Exhaust all choices on a small cyclic index set, including short
    # vertical intervals, and enumerate words as genuine sets of pairs.
    modulus, delta = 5, 3
    choices = [(a, b) for a in (1, 2) for b in range(a, delta + 1)]
    checks = 0
    for intervals in product(choices, repeat=modulus - 2):
        data = [(0, 1), (1, delta), *intervals]
        if data[-1][0] != 1:
            continue
        words = {(0, 0)}
        for j in range(1, 7):
            words = {
                (x + index - 1, y + z)
                for x, y in words
                for index, (a, b) in enumerate(data)
                for z in range(a, b + 1)
            }
            for i in range(modulus):
                slice_y = {y + x // modulus for x, y in words if x % modulus == i}
                v = (i + j) % modulus
                low = data[v][0] - (i + j) // modulus
                assert slice_y == set(range(low, max(slice_y) + 1))
                checks += 1
    return checks


# Hand-sized analogue with even k, M = 3nk, C greater than all prefix
# cost adjustments, and P exceeding twice the loss per 2k plateau.
q, k, n = 3, 40, 15
M = 3 * n * k
delta, C, P = 500, 60, 160
w = delta - 1
H = q * w
I = np.arange(M)
times = np.arange(1, H + 1)


def example():
    # Index M-1 in the arrays denotes the letter with actual index -1.
    cap = np.where(I % 2, 1, np.minimum(55, 1 + (6 * I + k) // (2 * k)))
    linear = P + 36 * np.maximum(0, M - 2 * k - I) // 100
    f = np.minimum(delta - cap, linear + C * (I % 2 == 0))
    small = (I >= k) & (I <= 3 * k)
    f[small] = (I[small] % 2) * C
    f[0], f[-1] = 0, delta - 1
    g = np.ones(M, dtype=int)
    g[-1] = 0
    pairs = [
        (56, 62, 0, (1, 0, 1)),
        (777, 789, 498, (1, 1, 1)),
        (981, 991, 425, (1, 0, 1)),
        (1701, 1711, 160, (0, 1, 1)),
    ]
    for x, _, _, mask in pairs:
        g[x + q - 1 : x + 2 * q - 1] += mask
    f = np.minimum(f, delta - g)
    A, B = f.copy(), f.copy()
    predicted = np.zeros(H, dtype=int)
    for x, y, a, mask in pairs:
        A[x], A[y], B[x], B[y] = a, a + 1, a + 1, a
        for t, bit in enumerate(mask, 1):
            h = (q - t) * w + a + 1
            if h >= t + q:
                predicted[h - 1] += bit
    A[98], B[98] = 0, 1
    predicted[: (q - 1) * w] += 1
    for r in range(2, 2 * q):
        x, y = 3 * r * k - 2, 3 * r * k + 2
        assert A[x] == A[y]
        A[y] -= 1
        B[x] -= 1
        end = max(r + q, (q - r) * w + A[y] + 1)
        predicted[r - 1 : end - 1] += 1
    assert np.all(A + g <= delta) and np.all(B + g <= delta)
    return A, B, g, predicted


def convolution_step(prev, letter, maximum):
    # Every old residue + every letter, explicitly. Convolve as integers
    # first, then fold back the carries. No shortcut from the proof.
    result = np.full(2 * M, -10**8 if maximum else 10**8, dtype=int)
    operation = np.maximum if maximum else np.minimum
    for i, y in enumerate(prev):
        part = result[i : i + M]
        operation(part, y + letter, out=part)
    return operation(result[:M], result[M:] + 1)


def check_endpoints():
    A, B, g, predicted = example()
    low, top_A, top_B = g.copy(), -A, -B
    for array in (low, top_A, top_B):
        array[-1] -= 1
    first = [a.copy() for a in (low, top_A, top_B)]
    actual = np.zeros(H, dtype=int)
    checks = 0
    for j in range(1, n + 4):
        if j > 1:
            low = convolution_step(low, first[0], False)
            top_A = convolution_step(top_A, first[1], True)
            top_B = convolution_step(top_B, first[2], True)
        assert np.array_equal(low, g[(I + j) % M - 1] - (I + j) // M)
        for f, top in [(A, top_A), (B, top_B)]:
            if j == 1:
                wanted = -f.copy()
                wanted[-1] -= 1
            elif j <= n:
                wanted = -f.copy()
                covered = (I >= 2 * k) & (I <= 3 * j * k)
                wanted[covered] = -(I[covered] % 2) * C
                wanted[1:k] = 1 - P - C * (I[1:k] % 2 == 0)
                wanted[-1] = -P if j < n else -C
                wanted[0] = int(j == n)
            else:
                wanted = (3 * j * k - I) // M - (I % 2) * C
            assert np.array_equal(top, wanted), (j, np.flatnonzero(top != wanted))
        checks += 3 * M
        # Compare the exposed lengths of all different slices, clipping
        # each one at the next lower endpoint whenever that slice exists.
        for i in np.flatnonzero(top_A != top_B):
            assert 0 < i < M - j - q
            next_low = (j + q) * w + g[i + j + q - 2]
            ceiling = np.where(times >= j + q, next_low - 1, 10**8)
            base = j * (w + delta) + times - j
            exposed = np.minimum(ceiling, base + top_A[i])
            exposed -= np.minimum(ceiling, base + top_B[i])
            actual += np.where(times >= j, exposed, 0)
    assert np.array_equal(actual, predicted), np.flatnonzero(actual != predicted)
    return checks


if __name__ == "__main__":
    print(f"{check_intervals()} exact interval and minimum checks")
    print(f"{check_endpoints()} endpoint checks, {H} differential checks")
