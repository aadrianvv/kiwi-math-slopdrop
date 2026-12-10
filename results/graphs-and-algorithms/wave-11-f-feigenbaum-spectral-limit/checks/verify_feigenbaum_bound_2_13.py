#!/usr/bin/env python3
"""Exact rational pivot replay for the Feigenbaum Perron upper bound (n = 2..13)."""
from fractions import Fraction

for n in range(2, 14):
    x = Fraction(n + 1)
    y, d = x, Fraction(1)
    for _ in range(n):
        assert y > 0, f"Pivot nonpositive at n={n}"
        q = d * d / y
        y, d = y - 2 * q, 1 + q
    assert (x + y) / 2 > d, f"Final Schur inequality failed at n={n}"

print("All 12 exact rational Feigenbaum Perron bound checks (n = 2..13) passed.")
