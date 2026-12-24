"""Small independent checks for triples.md and the width inequality in quadratic.md."""
from itertools import product
from math import prod


def check_triples(shape):
    # Enumerate maximal pairwise disjoint line families. A family is maximal
    # precisely when the remaining singletons do not contain a full line.
    points = list(product(*(range(n) for n in shape)))
    lines = []
    for axis in range(3):
        for v in points:
            if v[axis] == 0:
                lines.append(frozenset(w for w in points
                               if all(w[j] == v[j] for j in range(3) if j != axis)))
    neighbors = {x: {y for y in lines if x.isdisjoint(y)} for x in lines}

    def maximal(chosen, possible, rejected):
        if not possible and not rejected:
            yield chosen
            return
        pivot = max(possible | rejected, key=lambda x: len(possible & neighbors[x]))
        for line in possible - neighbors[pivot]:
            yield from maximal(chosen + [line], possible & neighbors[line],
                               rejected & neighbors[line])
            possible.remove(line)
            rejected.add(line)

    planes = [{line for line in lines if len(line) == shape[axis]
               and all(v[j] == c for v in line)}
              for axis in range(3) for j in range(3) if j != axis for c in range(shape[j])]
    count = sum(all(not p.issubset(chosen) for p in planes)
                for chosen in maximal([], set(lines), set()))
    assert count == prod(2**n - 2 for n in shape)
    print(shape, count, "irreducible systems")


def check_width(A, B):
    n = A * B
    shapes = {d: [sum(1 << x for x in range(i, n, d)) for i in range(d)]
              for d in range(1, n + 1) if n % d == 0}
    allowed = [d for d in shapes if d % 3 == 0]

    def enumerate_holes(i, holes):
        if i < len(allowed):
            yield from enumerate_holes(i+1, holes)
            for box in shapes[allowed[i]]:
                if holes & box == box:
                    yield from enumerate_holes(i+1, holes ^ box)
        else:
            yield holes

    count = 0
    for holes in enumerate_holes(0, (1 << n)-1):
        count += 1
        D = holes.bit_count() - A - (B-1)//2
        S = sum(n//d for d, boxes in shapes.items() if any(holes & x == x for x in boxes))
        assert 2*S <= 4*A + 3*B + 12*D
    print((A, B), count, "common-3 families")


if __name__ == "__main__":
    check_triples((2, 3, 5))
    check_triples((2, 3, 7))
    check_width(4, 3)
    check_width(2, 9)
    check_width(4, 9)
