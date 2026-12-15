"""Exact finite diagnostics for the fixed-dimension constructions; standard library only.

This script checks examples and identities, not the undecidability theorem.
Run from the proof directory: python3 -I -B checks/verify.py
"""

from fractions import Fraction as F
from itertools import product


def sat(x):
    return min(1, max(-1, x))


def layer_counts():
    a = [18, 19, 73 * (128 + 17) + 2]
    s = 128
    while s > 1:
        a += [73 * (s + 17) + 2, 73 * (s // 2 + 17) + 2]
        s //= 2
    a += [73 * 35 + 2, 73 * 18 + 2, 20, 54]
    assert (len(a), sum(a)) == (21, 59786)
    assert 2 * len(a) - 1 == 41 and 3 * sum(a) == 179358
    # For each step j -> j+1 in one packet, the auxiliary entries at
    # the destination layer were produced one step earlier from j-1.
    for j in range(len(a)):
        dest = (j + 1) % len(a)
        assert (dest - 2) % len(a) == (j - 1) % len(a)
    print("21 layer inputs:", a, "sum:", sum(a))


def scalar_checks():
    levels = [F(i, 8) for i in range(-8, 9)]
    for p, q in product(levels, repeat=2):
        assert sat(p - sat(p - q - 1) - 1) == min(p, q)
    for z, h, v in product(levels, repeat=3):
        z0 = sat(2 * z)
        g = sat(2 * z - z0)
        nz = sat(g + h - sat(g + h))
        nv = sat(v - F(1, 2) * (sat(v + 2 * z0) + sat(v - 2 * z0)))
        if abs(z) <= F(1, 2):
            assert nz == 0
        if z == 0:
            assert nv == 0
        if z >= F(1, 2) and h >= 0:
            assert nz == max(0, 2 * z - 1 - (1 - h))
            assert nv == v
        if abs(z) >= F(3, 4):
            assert min(abs(z), abs(z0), abs(g)) >= F(1, 2)
    for k in range(1, 30):
        r = 1 - F(1, 2 ** (k + 4))
        t = r
        for _ in range(k):
            t = r * (2 * sat(t) - sat(2 * t))
        assert t > 0
    print("Signed minimum, clock and output gates checked on /8 grid; Q5 at k=1..29")


# A ternary alphabet and three nonhalting states, including a transition
# to state zero. No instruction has source state zero.
alphabet = 3
base = 2 * alphabet
ell = 2
D = 2 ** ell
table = {
    (q, d): ((q + d + 1) % 4, (2 * d + q) % 3, (q + d) % 3)
    for q in (1, 2, 3) for d in range(3)
}
records = [(q, d, e, *table[q, d]) for q, d in table for e in range(alphabet)]
T = len(records) * (ell + 1)


def encode(values, radix):
    result = F(0)
    for value in reversed(values):
        result = (2 * value + result) / radix
    return result


program = tuple(
    encode([int(bit) for row in records for bit in format(row[i], "02b")], 4)
    for i in range(6)
)


def read_top(p):
    found = [d for d in range(alphabet) if 0 <= base * p - 2 * d <= 1]
    assert len(found) == 1
    return found[0]


def field_status(z, internal):
    lo, hi = (-F(1, 4), F(1, 4)) if internal else (0, 1)
    skip_lo, skip_hi = (-F(3, 4), F(3, 4)) if internal else (-1, 2)
    if lo <= z <= hi:
        return 0
    if z <= skip_lo or z >= skip_hi:
        return 1
    raise AssertionError("encountered a gap on an honestly coded test")


def scan(x, y, Q):
    u = list(program)
    v = [F(0)] * 6
    t, g = F(1), F(1)
    for row in records:
        for _ in range(ell):
            assert t >= F(1, ell) and g >= F(1, T)
            for i in range(6):
                b, = [b for b in (0, 1) if 0 <= 4 * u[i] - 2 * b <= 1]
                u[i] = 4 * u[i] - 2 * b
                v[i] = 2 * v[i] + F(b, D)
            t -= F(1, ell)
            g -= F(1, T)
        assert t == 0 and g >= F(1, T)
        assert tuple(D * w for w in v) == row
        X, Y = base * x - 2 * D * v[1], base * y - 2 * D * v[2]
        if any(field_status(z, j == 0) for j, z in enumerate((D * (Q - v[0]), X, Y))):
            v = [F(0)] * 6
            t = F(1)
            g -= F(1, T)
            continue
        e, new, j = D * v[2], D * v[4], D * v[5]
        push = lambda d, w: (2 * d + w) / base
        if j == 0:
            pair = X, push(new, y)
        elif j == 1:
            pair = push(e, push(new, X)), Y
        else:
            assert j == 2
            pair = push(new, X), y
        return *pair, v[3]
    assert g == 0
    return None


def tape_checks():
    for d, tail in product(range(alphabet), (F(0), F(1))):
        x = (2 * d + tail) / base
        assert read_top(x) == d
        for j in range(alphabet):
            assert field_status(base * x - 2 * j, False) == int(j != d)
    total = 0
    # Compare the register scanner against a literal doubly infinite
    # zero-background tape with write and head movement.
    for initial, word in product(range(4), product(range(3), repeat=4)):
        cells = dict(enumerate(word, -2))
        q, head = initial, 0
        x = encode(list(word[2:]), base)
        y = encode(list(word[:2])[::-1], base)
        Q = F(q, D)
        for _ in range(8):
            total += 1
            assert Q == F(q, D)
            assert read_top(x) == cells.get(head, 0)
            assert read_top(y) == cells.get(head - 1, 0)
            result = scan(x, y, Q)
            if q == 0:
                assert result is None
                break
            q, written, move = table[q, cells.get(head, 0)]
            cells[head] = written
            head += (1, -1, 0)[move]
            x, y, Q = result
            assert x == encode([cells.get(i, 0) for i in range(head, max(cells) + 1)], base)
            assert y == encode([cells.get(i, 0) for i in range(head - 1, min(cells) - 1, -1)], base)
    print("Scans checked against a literal tape:", total, "including exhausted scans")


if __name__ == "__main__":
    layer_counts()
    scalar_checks()
    tape_checks()
