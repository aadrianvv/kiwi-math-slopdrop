"""Finite tests for the folded-cube draft. Run with Python 3.10+."""

from itertools import combinations, product
from random import Random


def transform(values, inverse=False):
    """Boolean lattice inversion or its inverse."""
    data = list(values)
    step = 1
    while step < len(data):
        for y in range(len(data)):
            if y & step:
                data[y] += (1 if inverse else -1) * data[y ^ step]
        step *= 2
    return data


def column(k, subset, j):
    parity = 0
    for _ in range(j + 1):
        bit = (subset ^ parity) & -(subset ^ parity)
        parity |= bit
    rest = subset ^ parity
    return [int(y & rest == rest) * ((y & parity).bit_count() % 2)
            for y in range(1 << k)]


def test_columns():
    count = 0
    for k in range(1, 9):
        for subset in range(1, 1 << k):
            for j in range(subset.bit_count()):
                f = column(k, subset, j)
                coeff = transform(f)
                assert coeff[subset] == (-2) ** j
                assert transform(coeff, inverse=True) == f
                for y, a in enumerate(coeff):
                    if a:
                        assert y & subset == y
                        assert abs(a) == 2 ** (y.bit_count() - subset.bit_count() + j)
                count += 1
    return count


def test_signs():
    # Keep two high digits on each of three overlapping supports.
    # All offsets are even, as they must be on an even-dimensional cube.
    k, t, degree = 5, 3, 4
    columns = [column(k, subset, j) for subset in (15, 23, 31)
               for j in range(subset.bit_count() - 2, subset.bit_count())]
    rng = Random(107)
    offsets = [2 * rng.randrange(-5, 6) for _ in range(1 << k)]
    seen = set()
    ambiguities = 0
    for signs in product([-1, 1], repeat=len(columns)):
        f = tuple(sum(a * x for a, x in zip(row, signs)) for row in zip(*columns))
        assert f not in seen
        seen.add(f)
        small = [v if y.bit_count() <= degree else 0 for y, v in enumerate(f)]
        coeff = transform(small)
        recovered = transform([a if y.bit_count() <= degree else 0
                               for y, a in enumerate(coeff)], inverse=True)
        for value, estimated, offset in zip(f, recovered, offsets):
            assert (estimated - value) % (1 << t) == 0
            u = offset - 2 * value
            residue = (offset - 2 * estimated) % (1 << t)
            if residue % (1 << (t - 1)):
                decoded = abs(u) if abs(u) % (1 << t) == residue else -abs(u)
                assert (offset - decoded) // 2 == value
            else:
                ambiguities += 1
    assert 0 < ambiguities < len(seen) * (1 << k)
    return len(seen), ambiguities


def test_repair():
    # Four cyclic rounds on lists with distinct slopes mod 7. A given
    # erased entry can collide with each other erased entry at most once.
    data = [x * x - 12 for x in range(21)]
    checks = [[7 * i + (pos + i * r) % 7 for i in range(3)]
              for r in range(4) for pos in range(7)]
    sums = [sum(data[x] for x in row) for row in checks]
    count = 0
    for size in range(1, 5):
        for erased in combinations(range(len(data)), size):
            known = {x: v for x, v in enumerate(data) if x not in erased}
            while len(known) < len(data):
                before = len(known)
                for row, total in zip(checks, sums):
                    missing = [x for x in row if x not in known]
                    if len(missing) == 1:
                        known[missing[0]] = total - sum(known.get(x, 0) for x in row)
                assert len(known) > before
            assert list(map(known.get, range(len(data)))) == data
            count += 1
    return count


def test_calibration():
    # Exhaust all profiles for six odd blocks, optionally with one even block.
    count = 0
    for sizes in ([3, 1, 1, 1, 1, 1], [3, 1, 1, 1, 1, 1, 2]):
        first = {}
        rows = list(product([-1, 1], repeat=len(sizes)))
        for u in product(*(range(-s, s + 1, 2) for s in sizes)):
            vals = [abs(sum(a * b for a, b in zip(z, u))) for z in rows]
            signature = tuple(x - vals[0] for x in vals)
            assert first.setdefault(signature, vals[0]) == vals[0]
            count += 1
    for t in range(-100, 101):
        assert abs(t + 1) ** 2 - abs(t - 1) ** 2 == 4 * t
    return count


if __name__ == "__main__":
    print("Columns checked", test_columns())
    print("Sign inputs and erased readings", test_signs())
    print("Erasure patterns repaired", test_repair())
    print("Calibration profiles checked", test_calibration())
