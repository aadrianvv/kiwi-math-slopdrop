#!/usr/bin/env python3
"""Replay the exact integer coefficient premise of Audit1_1Finite.lean."""

from itertools import count
from pathlib import Path
from subprocess import check_output
import sys


def triangular_square(limit):
    """Convolution of the integer triangular indicator with itself."""
    support = []
    for u in range(limit + 1):
        t = u * (u + 1) // 2
        if t > limit:
            break
        support.append(t)
    out = [0] * (limit + 1)
    for i, a in enumerate(support):
        if a + a <= limit:
            out[a + a] += 1
        for b in support[i + 1:]:
            if a + b > limit:
                break
            out[a + b] += 2
    return out


def num_update(d, row):
    return [value - (row[n - d] if d <= n else 0)
            for n, value in enumerate(row)]


def den_update(d, row):
    out = [0] * len(row)
    for n, value in enumerate(row):
        out[n] = value + (out[n - d] if d <= n else 0)
    return out


def next_row(j, row):
    """Use a zero-based j to obtain the coefficient array for F_(j+1)."""
    odd = 2 * j + 1
    row = num_update(odd, num_update(odd, row))
    return den_update(odd + 3, den_update(odd + 1, row))


def replay(generator):
    output = check_output([sys.executable, str(generator), "--all"], text=True)
    lines = output.splitlines()
    witnesses = [tuple(map(int, line.split())) for line in lines[2:]]
    assert [m for m, _, _ in witnesses] == list(range(5, 10000))
    assert all(0 <= n <= 60000 and value < 0 for _, n, value in witnesses)

    active = witnesses
    sums = {m: 0 for m, _, _ in witnesses}
    row = []
    for j in count():
        odd = 2 * j + 1
        active = [(m, n, value) for m, n, value in active if odd * m <= n]
        if not active:
            break
        cutoff = max(n - odd * m for m, n, _ in active)
        if j == 0:
            row = den_update(2, triangular_square(cutoff))
        else:
            # All recurrence inputs for degree r have degree at most r.
            assert cutoff < len(row)
            row = next_row(j - 1, row[:cutoff + 1])
        for m, n, _ in active:
            sums[m] += row[n - odd * m]

    assert all(sums[m] == value < 0 for m, _, value in witnesses)
    print(f"Exact Lean recurrence replay passed at all {len(witnesses)} finite multiplicities.")


if __name__ == "__main__":
    generator = (Path(sys.argv[1]) if len(sys.argv) > 1
                 else Path(__file__).with_name("analytic-andrews-finite.py"))
    replay(generator)
