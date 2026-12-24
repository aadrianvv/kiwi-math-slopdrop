"""Finite checks for the signed quotients and three example families."""
from itertools import combinations, product


def check_graph(vertices, edge, numerator):
    n = len(vertices)
    neighbors = {x: {y for y in vertices if edge(x, y)} for x in vertices}
    assert all(x not in neighbors[x] and len(neighbors[x]) == n // 2 for x in vertices)
    assert all((x in neighbors[y]) == (y in neighbors[x]) for x, y in combinations(vertices, 2))
    edges = [(x, y) for x, y in combinations(vertices, 2) if edge(x, y)]
    assert len(edges) == n * n // 4
    third = {(x, y): neighbors[x] & neighbors[y] for x, y in edges}
    assert {len(z) for z in third.values()} == ({n // 6} if numerator == 6 else {0, n // 6})
    assert sum(map(len, third.values())) * 432 == 3 * numerator * n**3
    for triangle in combinations(vertices, 3):
        if not all(edge(x, y) for x, y in combinations(triangle, 2)):
            continue
        # Adding one vertex in each of the three classes changes the
        # number of common neighbors on an edge by at most one.
        assert all(len(set(triangle) & z) <= 1 for z in third.values())
        assert len(edges) + 3 * n // 2 + 3 == (n + 3) ** 2 // 4 + 1


def check_signed(r):
    p = 3 * r
    free = list(combinations(range(1, p), 2))
    count = 0
    for choices in product((-1, 1), repeat=len(free)):
        signs = [[int(i != j) for j in range(p)] for i in range(p)]
        for (i, j), sign in zip(free, choices):
            signs[i][j] = signs[j][i] = sign
        if not all(sum(signs[i][j] * signs[j][k] * signs[k][i] == 1 for k in range(p)) == r
                   for i, j in combinations(range(p), 2)):
            continue
        count += 1

        def adjacent(x, y):
            i, a = x
            j, b = y
            return a != b if i == j else signs[i][j] == a * b

        check_graph(list(product(range(p), (-1, 1))), adjacent, r + 3)
    print(f"r={r}, normalized labeled solutions={count}")
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks")
    assert check_signed(1) == 1
    assert check_signed(2) == 12  # labeled five-cycles
    check_graph(list(product(range(3), range(4))),
                lambda x, y: x[0] != y[0] and x[1] != y[1], 6)
    print("Three densities and triangle enlargements checked")
