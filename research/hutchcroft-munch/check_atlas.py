"""Optional regression test using the NetworkX graph atlas and SciPy."""
from collections import Counter
import gzip
import sys

import numpy as np
from scipy.optimize import linear_sum_assignment

from check import feasible


def curvature_ok(x, y, adj, distances):
    # Replicate each half-lazy law to the same number of equal atoms.
    left = ([x] * len(adj[x]) + list(adj[x])) * len(adj[y])
    right = ([y] * len(adj[y]) + list(adj[y])) * len(adj[x])
    costs = distances[np.ix_(left, right)]
    return costs[linear_sum_assignment(costs)].sum() <= len(left)


def test(path):
    counts = Counter()
    graphs = 0
    with gzip.open(path, 'rt') as source:
        entries = source.read().split('GRAPH ')[1:]
    for entry in entries:
        graph_id, size, *edges = entry.strip().splitlines()
        n = int(size.split()[1])
        if n < 3:
            continue
        edges = [tuple(map(int, line.split())) for line in edges]
        adj = [set() for _ in range(n)]
        distances = np.full((n, n), n, dtype=int)
        np.fill_diagonal(distances, 0)
        for x, y in edges:
            adj[x].add(y)
            adj[y].add(x)
            distances[x, y] = distances[y, x] = 1
        for k in range(n):
            distances = np.minimum(distances, distances[:, k, None] + distances[None, k, :])
        if distances.max() >= n:
            continue
        if not all(curvature_ok(x, y, adj, distances) for x, y in edges):
            continue
        graphs += 1
        degrees = list(map(len, adj))
        for root in range(n):
            levels = distances[root]
            order = sorted(range(n), key=lambda x: levels[x])
            arcs = [(x, y) for x in range(n) for y in adj[x] if levels[y] == levels[x]+1]
            for mask in range(1, 1 << n):
                if not (mask >> root) & 1:
                    continue
                vertices = [v for v in order if (mask >> v) & 1]
                if any(y in vertices and x not in vertices for x, y in arcs):
                    continue
                arrows = [(x, y) for x, y in arcs if y in vertices]
                for cap in (1, 2):
                    if feasible(vertices, arrows, degrees, cap):
                        counts[cap] += 1
                        break
                else:
                    raise RuntimeError((graph_id, root, vertices))
    print(graphs, counts)
    assert graphs == 820 and counts == {1: 137397, 2: 32}


if __name__ == '__main__':
    test(sys.argv[1])
