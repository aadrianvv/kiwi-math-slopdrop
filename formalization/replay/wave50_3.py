"""Replay the finite premises of Wave50_3.eight_real_squares_of_certificate.

Run with Python 3 and the path to the packet's rank-eight-certificate.json.
All polynomial coefficients below use the common denominator D squared.
"""
import json
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys


def verify(path):
    data = json.loads(path.read_text())
    denominator = data["D"]
    pivots = data["p"]
    if type(denominator) is not int or denominator <= 0:
        raise ValueError("invalid common denominator")
    if len(pivots) != 8 or len(set(pivots)) != 8 or not set(pivots) <= set(range(16)):
        raise ValueError("invalid pivot cells")
    pairs = list(combinations_with_replacement(range(4), 2))
    keys = list(product(pairs, repeat=2))
    n = len(keys)
    fixed = {(cell, t) for row, cell in enumerate(pivots) for t in range(row + 1, 8)}
    free = [z for z in product(range(16), range(8)) if z not in fixed]
    center, matrix = data["x"], data["inv"]
    if len(free) != n or len(center) != n or len(matrix) != n:
        raise ValueError("invalid certificate dimension")
    if any(len(row) != n for row in matrix):
        raise ValueError("invalid affine row length")
    if any(type(x) is not int for row in [center, *matrix] for x in row):
        raise ValueError("noninteger certificate numerator")

    # a[t,cell] = (center[index] + matrix[index] * w) / D.
    # Group ordered products exactly as coefficient in the Lean module.
    terms = {key: [] for key in keys}
    for i, (cell, t) in enumerate(free):
        r, c = divmod(cell, 4)
        for j, (other, s) in enumerate(free):
            if s == t:
                u, v = divmod(other, 4)
                key = (tuple(sorted((r, u))), tuple(sorted((c, v))))
                terms[key].append((i, j))

    scale = denominator**2
    maxima = [0, 0, 0]
    for k, ((r, u), (c, v)) in enumerate(keys):
        target = int(r == u and c == v) + 2 * int(len({r, u, c, v}) == 4)
        # Expand X[k] - (coefficient a k - targetCoeff k). Each ordered
        # quadratic term is retained, including the two orders on the diagonal.
        b = target * scale
        linear = [scale if h == k else 0 for h in range(n)]
        quadratic = [[0] * n for _ in range(n)]
        for i, j in terms[keys[k]]:
            b -= center[i] * center[j]
            for h in range(n):
                linear[h] -= center[i] * matrix[j][h] + center[j] * matrix[i][h]
                factor = matrix[i][h]
                quadratic[h] = [old - factor * value
                                for old, value in zip(quadratic[h], matrix[j])]
        bounds = [abs(b), sum(map(abs, linear)), sum(sum(map(abs, row)) for row in quadratic)]
        maxima = list(map(max, maxima, bounds))
    if maxima[0] * 10**12 > scale or maxima[1] * 10**10 > scale or maxima[2] > 65000 * scale:
        raise ValueError("fixed-point certificate exceeds a Lean row bound")
    print(f"Checked {n} polynomial rows. Common denominator {scale}.")
    print("Maximum constant, linear and quadratic row numerators:", *maxima)


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
