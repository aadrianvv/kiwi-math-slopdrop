"""Finite case checks for the threshold proof. No asymptotic claims tested."""
from itertools import combinations, permutations, product


def check_signs(p):
    def sign(i, j):
        if i == j:
            return 0
        if p == 3 or 0 in (i, j) or (i - j) % 5 in (1, 4):
            return 1
        return -1

    cells = list(product(range(p), [-1, 1]))
    rows = {}
    for i, s in cells:
        rows[i, s] = frozenset((j, t) for j, t in cells
                               if (i == j and s != t) or sign(i, j) == s * t)
    for i in range(p):
        assert rows[i, 1].isdisjoint(rows[i, -1])
        assert len(rows[i, 1]) == len(rows[i, -1]) == p
    allowed = set()
    for signs in product([-1, 1], repeat=p):
        chosen = frozenset(enumerate(signs))
        if all(len(rows[u] & chosen) <= p // 3 for u in chosen):
            allowed.add(chosen)
    assert len(allowed) == 2 * p and allowed == set(rows.values())
    shared = set()
    for u, v in combinations(cells, 2):
        common = rows[u] & rows[v]
        if v not in rows[u]:
            assert len(common) == 2 * p // 3
        elif u[0] != v[0]:
            assert len(common) == p // 3
            shared.add(common)
        else:
            assert not common
    if p == 6:
        assert shared == {frozenset([u, v]) for u, v in combinations(cells, 2)
                          if v not in rows[u]}
        for i, j in product(range(p), repeat=2):
            assert sum(sign(i, k) * sign(k, j) for k in range(p)) == 5 * (i == j)
        for signs in product((-1, 1), repeat=6):
            def negative(i, j):
                return sign(i, j)*signs[i]*signs[j] < 0
            if any(all(negative(v[i], v[i+1]) for i in (0, 2, 4))
                   for v in permutations(range(6))):
                continue
            # A simple 2-regular graph on five vertices is a five-cycle.
            assert sorted(sum(negative(i, j) for j in range(6))
                          for i in range(6)) == [0, 2, 2, 2, 2, 2]
    print(f"{2*p} admissible signed profiles, all codegrees checked")


def check_construction(h, n):
    grid = list(product(range(3), range(4)))
    cells = grid + [None]
    large = (n + 6*h) // 12
    size = {(i, j): large - 3*h*(j == (3 if i < 2 else 2)) for i, j in grid}
    size[None] = 3*h
    assert min(size.values()) > 0 and sum(size.values()) == n
    edges = [(u, v) for u, v in combinations(cells, 2)
             if (v is None and u[1] < 2)
             or (v is not None and u[0] != v[0] and u[1] != v[1])]
    rows = {u: set() for u in cells}
    for u, v in edges:
        rows[u].add(v)
        rows[v].add(u)
    assert sum(size[u]*size[v] for u, v in edges) == n*n // 4 + 9*h*h
    assert max(sum(size[w] for w in rows[u] & rows[v]) for u, v in edges) == n // 6 + h


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this check")
    for p in (3, 6):
        check_signs(p)
    for h in range(1, 21):
        check_construction(h, 30*h + 12)
    print("Checked 20 constructions with surplus 9 h^2")
