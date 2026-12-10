"""Replay the exact WestFiniteCheck predicate on the certificate from the proof."""

import ast
import sys
from pathlib import Path


def eulerian_rows(last):
    rows = [[1], [1]]
    for n in range(2, last + 1):
        prev = rows[-1]
        rows.append([
            (i + 1) * a + (n - i) * b
            for i, (a, b) in enumerate(zip(prev + [0], [0] + prev))
        ])
    return rows


def west6_coeffs(rows, n):
    coeffs = [6 * c for c in rows[n]]
    alpha = 15 * n - 30
    beta = 3 * n**2 - 12 * n + 10
    gamma = 12 * n**2 - 48 * n + 28
    corrections = [(1, 2, 26), (1, 3, alpha), (2, 3, alpha),
                   (1, 4, beta), (2, 4, gamma), (3, 4, beta)]
    for shift, delta, factor in corrections:
        for i, coefficient in enumerate(rows[n - delta]):
            coeffs[i + shift] -= factor * coefficient
    return coeffs


def scaled_eval(coeffs, a, b):
    numerator, power = 0, 1
    for coefficient in reversed(coeffs):
        numerator = a * numerator + coefficient * power
        power *= b
    return numerator


def parse_text_certificate(path):
    rows = {}
    for line in path.read_text().splitlines():
        n, count, *points = line.split()
        assert int(count) == len(points)
        assert int(n) not in rows
        rows[int(n)] = [tuple(map(int, p.split('/2^'))) for p in points]
    return rows


def parse_lean_certificate(path):
    declaration = path.read_text().split('def west6TestPoints : List (List Dyadic) :=', 1)[1]
    literal = declaration.split('/-- Exact finite premise', 1)[0].strip()
    return dict(enumerate(ast.literal_eval(literal), 6))


def main():
    lean_path, text_path = map(Path, sys.argv[1:])
    points = parse_lean_certificate(lean_path)
    assert list(points) == list(range(6, 130))
    assert points == parse_text_certificate(text_path)
    eulerian = eulerian_rows(129)
    for n, row in points.items():
        coeffs = west6_coeffs(eulerian, n)
        assert coeffs == coeffs[::-1] and coeffs[0] == 6
        assert len(row) == (n - 1) // 2
        prev_a, prev_b = 0, 1
        for i, (a, exponent) in enumerate(row):
            assert a > 0 and exponent >= 0
            a, b = -a, 2**exponent
            assert a * prev_b < prev_a * b and -b < a
            value = scaled_eval(coeffs, a, b)
            assert value < 0 if i % 2 == 0 else value > 0
            prev_a, prev_b = a, b
    print(f'WestFiniteCheck replay passed for {len(points)} rows and '
          f'{sum(map(len, points.values()))} exact dyadic signs.')


if __name__ == '__main__':
    main()
