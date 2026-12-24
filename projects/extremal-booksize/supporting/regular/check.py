"""Finite checks of the positive-codegree examples, not of exhaustiveness."""
from collections import Counter
from itertools import combinations, product


def bipartite(vertices, neighbors):
    colors = {}
    for start in vertices:
        if start in colors:
            continue
        colors[start] = 0
        stack = [start]
        while stack:
            x = stack.pop()
            for y in neighbors[x] & vertices:
                if y not in colors:
                    colors[y] = 1 - colors[x]
                    stack.append(y)
                elif colors[x] == colors[y]:
                    return False
    return True


def check(cells, adjacent, degree, codegree, nonbipartite=lambda c: False):
    # Expand cells to vertices. Recover twin classes from the actual neighborhoods.
    vertices = [(c, i) for c, size in cells.items() for i in range(size)]
    n = len(vertices)
    neighbors = {x: frozenset(y for y in vertices if adjacent(x[0], y[0]))
                 for x in vertices}
    assert all(x not in row and len(row) == degree for x, row in neighbors.items())
    twins = Counter(neighbors.values())
    assert len(twins) == sum(size > 0 for size in cells.values())
    assert all(twins[neighbors[x]] == cells[x[0]] for x in vertices)
    assert all(bipartite(neighbors[c, 0], neighbors) != nonbipartite(c)
               for c, size in cells.items() if size)

    p = n - 2 * degree + codegree
    edges = 0
    for x, y in combinations(vertices, 2):
        a, b = neighbors[x], neighbors[y]
        assert (y in a) == (x in b)
        if y in a:
            edges += 1
            assert len(a & b) == codegree
            assert n - len(a | b) == p
        elif a != b:
            assert 4 * len(a - b) >= p  # row separation used in stability
    assert 2 * edges == n * degree
    assert 3 * n * codegree == 6 * edges - n * n  # Edwards equality
    return tuple(sorted(twins.values()))


def grid(i, j):
    return i[0] != j[0] and i[1] != j[1]


def check_j(a, b):
    t = a + b
    cells = dict.fromkeys(product(range(3), repeat=2), t)
    for i in range(3):
        cells[i, 3], cells[3, i] = a, b

    def adjacent(x, y):
        return grid(x, y) and not (3 in x and 3 in y)

    return check(cells, adjacent, 6 * t, 2 * t,
                 lambda c: a > 0 and b > 0 and 3 not in c)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable assertions")
    for t in range(1, 7):
        check(dict.fromkeys(range(3), t), lambda i, j: i != j, 2 * t, t)
        for s in range(4, 11):
            cells = dict.fromkeys(product(range(3), range(s)), t)
            check(cells, grid, 2 * (s - 1) * t, (s - 2) * t)
        signatures = [check_j(t - b, b) for b in range(t + 1)]
        assert signatures == signatures[::-1]
        assert len(set(signatures)) == t // 2 + 1
    print("Checked 6 tripartite graphs, 42 grid blow-ups and 27 J(a,b) graphs.")
