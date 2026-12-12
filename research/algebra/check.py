"""Finite sanity checks for PROOF.md, using direct weighted matching enumeration."""
from functools import lru_cache
from itertools import combinations, product
from random import Random


def edges(profile, parts):
    for choices in product(*(combinations(p, b) for p, b in zip(parts, profile))):
        yield frozenset().union(*choices)


def enumerate_matchings(weights, modulus):
    # All arguments to count are covered sets. Selecting the edge through
    # their least vertex avoids any permutations of the matching.
    @lru_cache(None)
    def count(covered):
        if not covered:
            return 1
        pivot = min(covered)
        return sum(x * count(covered - e) for e, x in weights.items()
                   if pivot in e and e <= covered) % modulus

    return count


def fuse(weights, i, j, modulus):
    new = {}
    for e, x in weights.items():
        if j in e:
            if i in e:
                continue
            e = (e - {j}) | {i}
            x = -x
        new[e] = (new.get(e, 0) + x) % modulus
    return new


def double_fusion(m, k, modulus, rng):
    # Three-part tensor. Remove a distinguished vertex in part zero.
    parts = [tuple((a, i) for i in range(n))
             for a, n in enumerate((m - 1, m, m + k))]
    vertices = frozenset().union(*parts)
    weights = {e: rng.randrange(modulus) for e in edges((1, 1, 1), parts)}
    count = enumerate_matchings(weights, modulus)
    missing = list(map(frozenset, combinations(parts[2], k)))

    def column_entry(l, i, I):
        if i in I:
            return 0
        return count(vertices - I - {l, i})

    for l in parts[1]:
        for I in missing:
            for i0 in I:
                for i in parts[2]:
                    if i not in I:
                        assert column_entry(l, i, I) == column_entry(
                            l, i0, (I - {i0}) | {i})

    checked = 0
    for l, ll in combinations(parts[1], 2):
        once = fuse(weights, l, ll, modulus)
        for i, j in combinations(parts[2], 2):
            twice = fuse(once, i, j, modulus)
            merged_count = enumerate_matchings(twice, modulus)
            collision = all(
                (column_entry(l, i, I) - column_entry(ll, i, I)
                 - column_entry(l, j, I) + column_entry(ll, j, I))
                % modulus == 0 for I in missing)
            fused_zero = all(
                merged_count(vertices - {ll, j} - set(J)) == 0
                for J in combinations(set(parts[2]) - {j}, k))
            assert collision == fused_zero
            checked += 1
    return checked


def two_families(profile, n, modulus, rng):
    parts = [tuple((a, i) for i in range(n * b))
             for a, b in enumerate(profile)]
    vertices = frozenset().union(*parts)
    t = len(profile) - 1
    shape = (*profile[:-1], profile[-1] - 1)
    first = next(edges(shape, parts))
    second = next(s for s in edges(shape, parts) if not s & first)
    targets = set(parts[t]) - first - second
    weights = {e: rng.randrange(modulus) for e in edges(profile, parts)}
    left, right, base = {}, {}, {}
    for e, x in weights.items():
        if first <= e and not e & second:
            left[next(iter(e - first))] = x
        elif second <= e and not e & first:
            right[next(iter(e - second))] = x
        else:
            base[e] = x
    assert left.keys() == right.keys() == targets
    count = enumerate_matchings(base, modulus)
    expression = count(vertices)
    for i in targets:
        expression += left[i] * count(vertices - first - {i})
        expression += right[i] * count(vertices - second - {i})
        for j in targets - {i}:
            expression += (left[i] * right[j]
                           * count(vertices - first - second - {i, j}))
    full = enumerate_matchings(weights, modulus)
    assert expression % modulus == full(vertices)

    # The sparse supplement's last two stars. Matchings with an edge
    # covering both centers contribute to the constant term.
    v1, v2 = parts[0][:2]
    base = {e: x for e, x in weights.items() if not (e & {v1, v2})}
    count = enumerate_matchings(base, modulus)
    expression = sum(x * count(vertices - e)
                     for e, x in weights.items() if {v1, v2} <= e)
    for e, x in weights.items():
        if v1 not in e or v2 in e:
            continue
        for f, y in weights.items():
            if v2 in f and not (e & f):
                expression += x * y * count(vertices - e - f)
    assert expression % modulus == full(vertices)


def main():
    rng = Random(260806391)
    fusions = expansions = 0
    for modulus in [2, 3, 5, 6, 8]:
        for k in [1, 2, 3]:
            for _ in range(5):
                fusions += double_fusion(3, k, modulus, rng)
        for profile in [(2,), (1, 1), (3,), (1, 2), (1, 1, 1), (2, 2)]:
            for _ in range(5):
                two_families(profile, 3, modulus, rng)
                expansions += 1
    print(f"Passed {fusions} double-fusion comparisons and "
          f"{expansions} pairs of bilinear expansions.")


if __name__ == "__main__":
    main()
