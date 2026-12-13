"""Exhaustive check of the nonuniform seven-voter appendix only.
Run: python3 check.py. Standard library only, no inputs or random choices.
"""
from fractions import Fraction
from itertools import permutations, product


VOTERS = frozenset(range(7))
LINES = tuple(frozenset((i + j) % 7 for j in (0, 1, 3)) for i in VOTERS)
ORDERS = ("abc", "bca", "cab")
PAIRS = (("a", "b"), ("a", "c"), ("b", "c"))


def fano(votes):
    return any(line <= votes for line in LINES)


def majority(votes):
    return len(votes) >= 4


def check_rule(rule):
    # Every binary input occurs once; one-step upward changes suffice.
    for mask in range(1 << len(VOTERS)):
        votes = frozenset(i for i in VOTERS if mask & (1 << i))
        assert rule(votes) != rule(VOTERS - votes)
        assert rule(votes) == rule(frozenset((i + 1) % 7 for i in votes))
        for i in VOTERS - votes:
            assert not rule(votes) or rule(votes | {i})
    assert rule(VOTERS) and not rule(frozenset())


def comparisons(order):
    return tuple(order.index(a) < order.index(b) for a, b in PAIRS)


def probability(rule):
    linear = {comparisons(order) for order in permutations("abc")}
    assert len(linear) == 6
    total = rational = 0
    for profile in product(ORDERS, repeat=7):
        result = tuple(rule(frozenset(
            i for i in VOTERS if profile[i].index(a) < profile[i].index(b)
        )) for a, b in PAIRS)
        rational += result in linear
        total += 1
    assert total == 3 ** 7
    print(f"{rule.__name__}: {rational}/{total} = {Fraction(rational, total)}")
    return Fraction(rational, total)


if __name__ == "__main__":
    check_rule(fano)
    check_rule(majority)
    p, q = probability(fano), probability(majority)
    assert p == Fraction(435, 729)
    assert q == Fraction(379, 729)
    assert p - q == Fraction(56, 729)
    print("Gap:", p - q)

