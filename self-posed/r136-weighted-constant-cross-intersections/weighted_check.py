"""Enumerate cross-compatible family pairs via intersections of neighborhoods."""
from itertools import combinations_with_replacement
from math import comb


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def check(weights):
    n = len(weights)
    sets = range(1 << n)
    sums = [sum(weights[i] for i in indices(x)) for x in sets]
    checked = ties = 0
    for target in sorted(set(sums) - {0}):
        t = min(x.bit_count() for x in sets if sums[x] == target)
        bound = max((1 << (n-j))*comb(j, t) for j in range(t, n+1))
        neighbors = [sum(1 << y for y in sets if sums[x & y] == target)
                     for x in sets]
        # All nonempty B maximal for some A are intersections of these sets.
        candidates = set()
        for row in set(neighbors) - {0}:
            candidates.update({row & z for z in candidates} | {row})
        for b in candidates - {0}:
            a = [x for x in sets if neighbors[x] & b == b]
            checked += 1
            size = len(a) * b.bit_count()
            assert size <= bound, (weights, target, a, b)
            if size == bound:
                ties += 1
                active = 0
                for x in a:
                    for y in indices(b):
                        assert (x & y).bit_count() == t
                        active |= x & y
                if n != t:
                    assert all(weights[i]*t == target for i in indices(active))
    return checked, ties


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in range(1, 7):
        values = [check(w) for w in combinations_with_replacement(range(1, 6), n)]
        print(n, len(values), *map(sum, zip(*values)), flush=True)
