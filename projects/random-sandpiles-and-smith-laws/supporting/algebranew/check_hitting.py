"""Enumerate the two-target cosets of hitting.md, §3, over F_2 and F_3."""
from itertools import combinations, product
from collections import Counter


def check(p):
    vectors = list(product(range(p), repeat=4))

    def add(x, y, a=1):
        return tuple((s + a*t) % p for s, t in zip(x, y))

    def B(x, y):
        return sum(x[i]*y[(i+2) % 4] for i in range(4)) % p

    # All self-orthogonal planes and their translates.
    isotropic = [x for x in vectors[1:] if B(x, x) == 0]
    planes = set()
    for x, y in combinations(isotropic, 2):
        if B(x, y):
            continue
        plane = frozenset(add(add(vectors[0], x, a), y, b)
                          for a, b in product(range(p), repeat=2))
        if len(plane) == p**2:
            planes.add(plane)
    cosets = []
    for plane in planes:
        remaining = set(vectors)
        while remaining:
            z = min(remaining)
            C = {add(z, u) for u in plane}
            remaining -= C
            cosets.append(C)

    # For two copies of the sandpile group at a fixed update gap, the
    # directions in refresh.md have Q_1 + Q_2 identically zero.
    distributions = Counter()
    for U in planes:
        if all((x[0]*x[2] + x[1]*x[3]) % p == 0 for x in U):
            counts = Counter(x[1]*x[3] % p for x in U)
            distributions[tuple(counts[i] for i in range(p))] += 1
    assert distributions == {(p*p,) + (0,)*(p-1): 4,
                             (2*p-1,) + (p-1,)*(p-1): 2*(p-1)}
    pairs = list(product(range(p), repeat=2))
    for pair in combinations(pairs, 2):
        a, b = zip(*pair)

        def Q(c, x):
            return sum(c[i]*x[i]*x[i+2] for i in range(2)) % p

        def F(x, y):
            return (Q(a, x) + Q(a, y) - B(x, y)) % p

        count = 0
        for C in cosets:
            phases = {Q(b, x) for x in C}
            if len(phases) > 1 or any(F(x, y) for x in C for y in C):
                continue
            assert phases == {0}
            count += 1
            # The character average in (2), also giving mean leaf factor 1.
            for x in set(vectors) - C:
                assert Counter(F(x, y) for y in C) == dict.fromkeys(range(p), p)
        expected = p if (1, 0) in pair else 1
        for ab in pair:
            expected *= 3 if p == 2 and ab == (0, 0) else 2
        assert count == expected, (pair, count, expected)
    print(f"F_{p}: {len(cosets)} cosets tested for each of {len(list(combinations(pairs, 2)))} pencils")


if __name__ == "__main__":
    for prime in (2, 3):
        check(prime)
