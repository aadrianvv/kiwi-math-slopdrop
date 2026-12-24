"""Small integer grid checks, independent of the structural reduction."""
from itertools import combinations, permutations, product


def compositions(n, length):
    if length == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, length - 1):
                yield (i,) + tail


def profiles(s, q, r, k):
    for a in {0, 2 * (k // 2)}:
        for j, l in permutations(range(s), 2):
            x = [q - a // 2] * s
            x[j] += r + (s - 2) * (a // 2)
            x[l] -= k - a
            yield tuple(x)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def check_row(s, q, r, k):
    # For y=x-q every coordinate is at least -k, sum y=r-k.
    feasible = []
    for z in compositions(r + (s - 1) * k, s):
        x = tuple(v + q - k for v in z)
        if sum(sorted(x)[2:]) <= (s - 2) * q + r:
            feasible.append(x)
    candidates = set(profiles(s, q, r, k))
    assert candidates <= set(feasible)
    # Symmetry permits testing only nondecreasing linear objective coefficients.
    for coeff in set(tuple(sorted(c)) for c in product(range(3), repeat=s)):
        assert max(dot(coeff, x) for x in feasible) == max(dot(coeff, x) for x in candidates)


def check_envelope(s, q, r, K):
    # Enumerate (2) up to permutations fixing the distinguished first-row indices.
    best = None
    for a, b, c in compositions(K, 3):
        if not a <= b <= c:
            continue
        for x in set(tuple(sorted(x)) for x in profiles(s, q, r, a)):
            for y in set(profiles(s, q, r, b)):
                for z in set(profiles(s, q, r, c)):
                    edges = sum(sum(u) * sum(v) - dot(u, v)
                                for u, v in combinations([x, y, z], 2))
                    if best is None or edges > best:
                        best = edges
    n = 3 * (s * q + r) - K
    B = (s - 2) * q + r
    # Multiply (5) by 24s(s-2)^2.
    lhs = best * 24 * s * (s - 2)**2
    rhs = (8 * (s - 1) * (s - 2)**2 * n**2
           + (s - 1) * (3 * s - 8) * (3 * s * B - (s - 2) * n)**2)
    assert lhs <= rhs
    if r == 0 and K % 4 == 0:
        assert lhs == rhs
    if r == 1 and K == 3:
        assert best == (s - 1) * n**2 // (3 * s) + s - 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    for s in (5, 6):
        for r in range(s - 2):
            for k in range(3):
                check_row(s, 12, r, k)
            for K in range(6):
                check_envelope(s, 12, r, K)
    print("Checked 21 row optimizations and 42 integer grid envelopes.")
