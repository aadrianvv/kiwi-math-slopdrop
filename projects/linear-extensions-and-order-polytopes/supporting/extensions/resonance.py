"""Small exact checks for the two-part example at p=17/25.

Run with Python 3.10+ without -O. These checks cover the proposed
constructions and profile arithmetic, not optimization over all posets.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

P = F(17, 25)
A, B = F(4, 5), F(1, 5)


def count(n, edges):
    """Transitive closure, comparable pairs and ideal recursion."""
    pred = [0] * n
    for u, v in edges:
        pred[v] |= 1 << u
    for i in range(n):
        for v in range(n):
            if pred[v] & (1 << i):
                pred[v] |= pred[i]
    assert all(not (pred[v] & (1 << v)) for v in range(n))

    @lru_cache(None)
    def orders(left):
        if not left:
            return 1
        total = 0
        choices = left
        while choices:
            bit = choices & -choices
            choices ^= bit
            if not (pred[bit.bit_length() - 1] & left):
                total += orders(left ^ bit)
        return total

    answer = orders((1 << n) - 1)
    orders.cache_clear()
    return sum(mask.bit_count() for mask in pred), answer


def constructions(n):
    j = (n + 2) // 5
    m = n - j - 2
    large, small = list(range(m)), list(range(m, n - 2))
    x, y = n - 2, n - 1
    # Upper construction. Two antichain layers and one extra comparison.
    up = [(u, v) for u in large for v in small] + [(x, small[0])]
    # Lower construction. Two chains above y, with x following y and
    # preceding the two chains except for the first point of the small one.
    down = list(zip(large, large[1:])) + list(zip(small, small[1:]))
    down += [(y, x), (y, small[0]), (x, large[0]), (x, small[1])]
    plus_pairs, plus_count = count(n, up)
    minus_pairs, minus_count = count(n, down)
    pairs = comb(n, 2)
    assert plus_pairs == m * j + 1 == pairs - minus_pairs
    assert plus_pairs - (1 - P) * pairs == P * pairs - minus_pairs == F(1, 25)
    base = F(1, comb(n - 2, j))
    upper = F(plus_count, factorial(n)) / base
    lower = F(1, minus_count) / base
    # One specified vertex in the upper layer must follow x.
    # In the lower construction x may follow a first small-chain vertex.
    assert upper == 1 - F(j + 1, 2 * (n - 1))
    assert lower == 1 / (1 + F(j, n - 2))
    product = F(plus_count * minus_count, factorial(n))
    assert product == upper / lower
    print(f"n={n}: finite upper={upper}, reciprocal lower={lower}, product={product}")


def multipliers(q, h):
    if not q:
        return (F(1, h + 1),) * 2
    return A + B / (h + 1), A / (1 - B ** (h + 1))


def comparison(n):
    """Use a superset of the candidate list to avoid rounding any logs."""
    target = (n + 2) // 5
    required = (8 * comb(n, 2) + 24) // 25
    assert required - target * (n - 2 - target) == 1
    # All positive core sizes, even without imposing that j is smaller.
    best = [F(0), F(0)]
    for q in range(n - 1):
        for j in range(1, n - q):
            h = max(0, required - j * (n - q - j))
            if h > j - 1:
                continue
            # Divide out the common exponential factor at (2,target).
            ratio = (B / A) ** (j - target) * A ** (2 - q)
            for i, multiplier in enumerate(multipliers(q, h)):
                best[i] = max(best[i], ratio * multiplier)
    assert best == [F(9, 10), F(5, 6)], (n, best)
    assert best[0] / best[1] == F(27, 25)


if __name__ == "__main__":
    for n in (8, 13, 18, 23):
        constructions(n)
    for n in (53, 103, 203, 503):
        comparison(n)
    print("Profile comparisons passed: 9/10, 5/6, ratio 27/25.")
