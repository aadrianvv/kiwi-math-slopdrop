"""Exact, standard-library replay for the caterpillar density proof.

Run python3 -I -B -u checks/verify.py from the result directory. No floating point arithmetic.
"""
from fractions import Fraction as Q
from math import gcd


def p(v):
    a, b = v
    return b, a + b


def l(v):
    a, b = v
    return a, b * 2


def A(v):
    a, b = v
    return 3 / Q(3 * a + 7 * b)


def B(v):
    a, b = v
    return 3 / Q(7 * a + 10 * b)


def C(v):
    a, b = v
    return 35 / Q(9 * (4 * a + 11 * b))


rho = Q(3999, 4000)
gamma = Q(1001, 1000)
assert gamma * Q(399, 400) < rho
assert 3 * gamma < 4 * rho
assert Q(3, 2) < 2 * rho
assert 1 + Q(4, 8192) < gamma * rho
assert 2 * rho**4000 < 1

# At T=1, each difference consists of three reciprocal linear terms.
# Clearing the three displayed factors gives degree at most two, so three
# distinct rational evaluations certify the polynomial identity.
rows = [
    (A, C, Q(399, 400), 3600, (-228172, 270711, -77994), Q(1, 2), Q(2, 3)),
    (C, B, rho, 7200, (-283241, 459272, -172940), Q(3, 5), Q(1)),
    (A, C, Q(3, 2), 18, (-164, 4257, 207), Q(2, 3), Q(1)),
    (C, B, Q(3, 2), 18, (1498, 4790, 268), Q(1, 2), Q(3, 5)),
]
for parent, left, k, scale, (d, e, f), lo, hi in rows:
    for x in (lo, (lo + hi) / 2, hi):
        v = (1 - x, x)
        diff = k * parent(v) - left(p(v)) - C(l(v))
        den = ((4*x + 3) * (4*x + 11) if parent is A
               else (7*x + 4) * (7*x + 10))
        assert diff * scale * den * (9*x + 2) == d*x*x + e*x + f > 0
    assert d < 0 or min(d, e, f) > 0
print("Four exact numerator identities and interval signs verified.")


def kind(v):
    a, b = v
    h = gcd(a, b)
    assert h & (h - 1) == 0
    return {(1, 1): "A", (0, 1): "B", (1, 0): "C"}[((a // h) % 2, (b // h) % 2)]


def W(v):
    x = Q(v[1], sum(v))
    state = kind(v)
    if state == "A":
        return A(v) * (1 if x <= Q(2, 3) else 4)
    if state == "B":
        return gamma * B(v)
    return gamma * C(v) * (1 if x >= Q(3, 5) else 2)


def brute(word):
    # Rebuild the graph without using the vector transfer. Enumerate subsets.
    root, edges = 0, []
    for j, letter in enumerate(word, start=1):
        edges.append((1 << root) | (1 << j))
        if letter == "P":
            root = j
    a = b = 0
    for s in range(1 << (len(word) + 1)):
        if all((edge & s) != edge for edge in edges):
            if (s >> root) & 1:
                a += 1
            else:
                b += 1
    return a, b


level = [("", (1, 1), 0)]
checked = brute_checked = 0
for m in range(16):
    if m:
        pairs = {(sum(v), sum(p(v))) for word, v, j in level if word[0] == "P"}
        assert len(pairs) == 2**(m - 1)
    nxt = []
    for word, v, count in level:
        if m <= 9:
            assert brute(word) == v
            brute_checked += 1
        assert gcd(*v) == 2**count and sum(v) % 2**count == 0
        assert W(v) >= Q(1, 4 * sum(v))
        broken = int(kind(v) == "B")
        assert W(p(v)) + W(l(v)) / 2**(13 * broken) <= rho * W(v)
        nxt.extend([(word + "P", p(v), count),
                    (word + "L", l(v), count + broken)])
        checked += 1
    level = nxt
print(f"Verified {checked} spine words; {brute_checked} by independent subset enumeration.")
