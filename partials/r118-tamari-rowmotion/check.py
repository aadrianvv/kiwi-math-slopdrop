"""Direct small tests of the stack move. Python 3, standard library only."""
from fractions import Fraction
from functools import lru_cache
from math import prod
from random import Random

rng = Random(260912983)


def boxes(rows):
    return tuple((i, j) for i, row in enumerate(rows) for j in row)


@lru_cache(None)
def cliques(cells):
    """Enumerate maximal cliques from the conflict graph alone."""
    def conflict(u, v):
        (i, j), (k, l) = sorted((u, v))
        return u != v and j <= l and all(
            (a, b) in cells for a in range(i, k+1) for b in range(j, l+1)
        )
    adj = {v: {u for u in cells if conflict(u, v)} for v in cells}
    through = {v: [] for v in cells}

    def visit(path, allowed, excluded):
        if not allowed and not excluded:
            for v in path:
                through[v].append(path)
        while allowed:
            u = allowed.pop()
            visit(path + (u,), allowed & adj[u], excluded & adj[u])
            excluded.add(u)

    visit((), set(cells), set())
    return through


def sweep(x, cells, cap, H):
    y = x.copy()
    through = cliques(cells)
    for v in cells:
        if cap is None:
            y[v] = H / sum(prod(y[p] for p in path) for path in through[v])
        else:
            y[v] = cap - max(sum(y[p] for p in path) for path in through[v])
    return y


def one_case(rows, m, cap):
    H = Fraction(rng.randrange(1,8), rng.randrange(1,8))
    source = boxes(rows)
    ferrers = boxes(rows[:m])
    target = boxes(rows[:m] + [range(row.start+1, row.stop+1) for row in rows[m:]])

    def move(z):
        u = sweep(z, ferrers, cap, H)
        return {(i, j + int(i >= m)): value for (i, j), value in u.items()}

    if cap is None:
        x = {v: Fraction(rng.randrange(1, 7), rng.randrange(1, 7)) for v in source}
    else:
        x = dict.fromkeys(source, 0)
        order = list(source)
        rng.shuffle(order)
        for v in order:
            slack = cap - max(sum(x[p] for p in path) for path in cliques(source)[v])
            x[v] = rng.randrange(slack + 1)
    w, y = sweep(x, source, cap, H), move(x)
    assert move(w) == sweep(y, target, cap, H)
    if cap is not None:
        assert min(y.values()) >= 0
        assert all(sum(y[p] for p in path) <= cap
                   for paths in cliques(target).values() for path in paths)
    statistic = prod if cap is None else sum
    for i in range(m):
        assert statistic(y[i, j] for j in rows[i]) == statistic(w[i, j] for j in rows[i])


if __name__ == "__main__":
    for case in range(250):
        m, n = rng.randrange(1, 5), rng.randrange(2, 6)
        widths = sorted((rng.randrange(n, n+4) for _ in range(m-1)), reverse=True)
        rows = [range(k) for k in widths + [n]]
        a, b = 0, n-1
        for _ in range(rng.randrange(1, 5)):
            a = rng.randrange(a, b)
            b = rng.randrange(a+1, b+1)
            rows.append(range(a, b))
        one_case(rows, m, rng.randrange(1, 60))
        one_case(rows, m, None)
    print("250 PL and 250 exact positive rational tests passed")
