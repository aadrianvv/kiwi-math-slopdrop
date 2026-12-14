#!/usr/bin/env python3
"""Exhaustive interval checks for n=3k+2 through n=20. Python 3.10+."""

from sys import argv


def partition(n):
    k = (n - 2) // 3
    assert n == 3 * k + 2
    visited = bytearray(1 << n)
    intervals = exceptional = 0

    def emit(bottom, top):
        assert bottom & top == bottom
        assert bottom.bit_count() >= 2
        assert top.bit_count() >= k + 2
        free = top ^ bottom
        current = free
        while True:
            member = bottom | current
            assert visited[member] == 0, (n, 'overlap', bottom, top, member)
            visited[member] = 1
            if current == 0:
                break
            current = (current - 1) & free

    for bottom in range(1, 1 << n):
        if bottom.bit_count() < 2:
            continue
        starts = [i for i in range(n) if (bottom >> i) & 1]
        lengths = [b - a for a, b in zip(starts, starts[1:] + [starts[0] + n])]
        digits = ''.join(str((length - 1) % 3 + 1) for length in lengths)
        marked = None
        if '3' in digits:
            if digits.count('3') > 1:
                continue
            marked = digits.index('3')
            other = digits[marked + 1:] + digits[:marked]
            if other != '2' + '21' * ((len(other) - 1) // 2):
                continue
            exceptional += 1
        else:
            pattern = '2' + '21' * ((len(digits) - 1) // 2)
            if len(pattern) == len(digits) and pattern in digits + digits:
                continue
        top = bottom
        for i, (start, length) in enumerate(zip(starts, lengths)):
            first = 2 if marked == i else int(digits[i])
            for offset in range(first, length, 3):
                top |= 1 << ((start + offset) % n)
        emit(bottom, top)
        intervals += 1
    assert sum(visited) == 2**n - n - 1
    print(f'n={n:2d} k={k}: {intervals} intervals, {exceptional} exceptional, '
          f'{sum(visited)} sets covered', flush=True)


if __name__ == '__main__':
    for n in range(2, 1 + (int(argv[1]) if len(argv) > 1 else 20), 3):
        partition(n)
