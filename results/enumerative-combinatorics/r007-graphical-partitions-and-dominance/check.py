"""Finite checks for the Durfee reductions in PROOF.md. Run with Python 3.

The finite checks do not test the asymptotic or probabilistic estimates.
"""

from itertools import accumulate, product


def partitions(n, cap):
    if n == 0:
        yield ()
    for first in range(min(n, cap), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def havel_hakimi(parts):
    """Independent graphicality test by removing the highest-degree vertex."""
    degrees = list(parts)
    while degrees and degrees[0]:
        degree = degrees.pop(0)
        if degree > len(degrees) or degrees[degree - 1] == 0:
            return False
        for i in range(degree):
            degrees[i] -= 1
        degrees.sort(reverse=True)
    return True


def durfee(parts):
    d = sum(length >= i for i, length in enumerate(parts, 1))
    # Counts of columns right of the square and rows below it, indexed from 1.
    x = [0] + [parts[i] - parts[i + 1] for i in range(d - 1)] + [parts[d - 1] - d]
    y = [0] * (d + 1)
    for length in parts[d:]:
        y[length] += 1
    return d, x, y


def sums_from_arrays(d, x, y, n):
    """Cumulative rows. Interchange x and y to get cumulative columns."""
    values = [k * d + sum(min(k, i) * x[i] for i in range(1, d + 1))
              for k in range(d + 1)]
    for i in range(d, 0, -1):
        for _ in range(y[i]):
            values.append(values[-1] + i)
    return values + [values[-1]] * (n + 1 - len(values))


def check():
    shapes = graphical = pairs = dominant = unequal = 0
    for n in range(1, 31):
        records = []
        for parts in partitions(n, n):
            d, x, y = durfee(parts)
            assert d*d + sum(i * (x[i] + y[i]) for i in range(1, d + 1)) == n
            rows = sums_from_arrays(d, x, y, n)
            cols = sums_from_arrays(d, y, x, n)
            direct = [0] + list(accumulate(parts)) + [n] * (n - len(parts))
            assert rows == direct, parts
            assert cols == [sum(min(k, p) for p in parts) for k in range(n + 1)], parts
            test = n % 2 == 0 and all(cols[k] >= rows[k] + k for k in range(1, d + 1))
            assert test == havel_hakimi(parts), parts
            shapes += 1
            graphical += test
            if n <= 18:
                records.append((parts, d, rows, cols, direct))

        for left, right in product(records, repeat=2):
            lam, dl, rl, cl, a = left
            mu, dm, rm, cm, b = right
            via_durfee = all(rl[k] >= rm[k] and cl[k] <= cm[k]
                             for k in range(1, max(dl, dm) + 1))
            direct = all(u >= v for u, v in zip(a, b))
            assert via_durfee == direct, (lam, mu)
            pairs += 1
            unequal += dl != dm
            dominant += direct

    print(f"Sizes 1 to 30: {shapes} shapes, {graphical} graphical")
    print(f"Sizes 1 to 18: {pairs} ordered pairs, {unequal} with unequal Durfee sides, "
          f"{dominant} with the first dominating the second")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enabled.")
    check()
