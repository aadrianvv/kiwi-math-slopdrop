#!/usr/bin/env python3
"""Check chromatic differences by graph coloring, not the sign-channel formula.

Python 3.10+, no third-party packages. Fix seven clique colors pointwise.
Compute each graph's remaining color count by generic factor elimination.
"""

from itertools import combinations, product


def make_graph(n, clauses, variant):
    A, B, C = 0, 1, 2
    P, Q = (3, 4), (5, 6)
    edges = set(combinations(range(7), 2))
    order = 7

    def edge(u, v):
        assert u != v
        edges.add(tuple(sorted((u, v))))

    def vertex(palette):
        nonlocal order
        v = order
        order += 1
        for anchor in range(7):
            if anchor not in palette:
                edge(anchor, v)
        return v

    literals = {}
    tests = []
    for i in range(1, n + 1):
        for j in (i, -i):
            literals[j] = vertex((A, B))
            tests.extend([(literals[j], (B, A))] * (1 if j == 1 else 2))
        edge(literals[i], literals[-i])
    for clause in clauses:
        w = vertex((C, A))
        tests.append((w, (C, A)))
        for literal in clause:
            edge(w, literals[literal])
    states = [P if j % 2 == 0 else Q for j in range(len(tests) + 1)]
    endpoints = []
    for j, pair in enumerate(states):
        palette = (pair[variant],) if j == 0 else (
            (pair[0],) if j == len(tests) else pair
        )
        endpoints.append(vertex(palette))
    for j, (logical, labels) in enumerate(tests):
        for b, c in product(range(2), repeat=2):
            w = vertex((states[j][b], states[j + 1][c], labels[b ^ c]))
            for v in (endpoints[j], endpoints[j + 1], logical):
                edge(w, v)
    return order, edges, len(tests)


def colorings(order, edges, k):
    # Every coloring in this count has the seven anchors fixed. The full
    # chromatic evaluation is obtained by multiplying by the falling factorial.
    assert k >= 7 and all(e in edges for e in combinations(range(7), 2))
    domains = {v: set(range(k)) for v in range(7, order)}
    for a, b in edges:
        if a < 7 <= b:
            domains[b].discard(a)
    factors = []
    for a, b in edges:
        if a >= 7:
            factors.append(((a, b), {
                (s, t): 1 for s in domains[a] for t in domains[b] if s != t
            }))

    total = 1
    while domains:
        neighbors = {v: set() for v in domains}
        for scope, _ in factors:
            for v in scope:
                neighbors[v].update(scope)
        v = min(domains, key=lambda a: (len(neighbors[a]), len(domains[a]), a))
        use = [f for f in factors if v in f[0]]
        factors = [f for f in factors if v not in f[0]]
        other = tuple(sorted(neighbors[v] - {v}))
        full = other + (v,)
        indexed = [(tuple(full.index(u) for u in scope), table)
                   for scope, table in use]
        result = {}
        for assignment in product(*(domains[u] for u in full)):
            count = 1
            for indexes, table in indexed:
                count *= table.get(tuple(assignment[i] for i in indexes), 0)
                if not count:
                    break
            if count:
                key = assignment[:-1]
                result[key] = result.get(key, 0) + count
        del domains[v]
        if not other:
            total *= result.get((), 0)
        else:
            factors.append((other, result))
    return total


def signed_solutions(n, clauses):
    def holds(a, clause):
        return any(a[abs(z) - 1] == (z > 0) for z in clause)
    return sum((-1)**a[0] for a in product(range(2), repeat=n)
               if all(holds(a, clause) for clause in clauses))


if __name__ == '__main__':
    tests = 0
    for n, formula in [
        (1, []), (1, [(1,)]), (1, [(-1,)]), (1, [(1,), (-1,)]),
        (1, [(1, -1)]), (2, [(1, 2)]), (2, [(-1, -2)]),
        (2, [(1, 2), (-1, -2)]), (2, [(1,), (2,)]),
        (3, [(-1, 2, 3)]),
    ]:
        G, H = [make_graph(n, formula, i) for i in range(2)]
        assert G[0] == H[0] and G[2] == H[2] and len(G[1] ^ H[1]) == 2
        difference = signed_solutions(n, formula)
        for k in range(7, 11):
            a = colorings(G[0], G[1], k)
            b = colorings(H[0], H[1], k)
            assert a > 0 and b > 0
            assert a - b == (11 - 2 * k)**G[2] * difference, (n, formula, k)
            tests += 1
        print(f'n={n}, clauses={formula}, order={G[0]}, signed={difference}')
    print('Checks passed:', tests)
