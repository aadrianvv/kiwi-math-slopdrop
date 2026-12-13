"""Exact local curvature verification for the finite staircase example."""
from collections import Counter
from functools import lru_cache
from math import lcm


def staircase(size):
    vertices = {(i, j) for j in range(-1, size + 1)
                for i in range(-size, j + 3)} - {(1, -1)}
    adj = {}
    for i, j in vertices:
        adj[i, j] = {(i - 1, j), (i + 1, j),
                     (i, j - 1), (i, j + 1)} & vertices
    adj[0, -1].add((1, 0))
    adj[1, 0].add((0, -1))
    return adj


def transport_slack(adj, x, y, lazy=True):
    """Minimum assignment cost subtracted from the common mass denominator."""
    scale = 2 if lazy else 1
    denominator = scale * lcm(len(adj[x]), len(adj[y]))

    def counts(v):
        return [denominator // 2 if lazy else 0] + [
            denominator // (scale * len(adj[v]))] * len(adj[v])

    def distance(u, v):
        if u == v:
            return 0
        if u in adj[v]:
            return 1
        if adj[u] & adj[v]:
            return 2
        # The path u,x,y,v has length at most three.
        return 3

    rows = [u for u, count in zip([x] + sorted(adj[x]), counts(x))
            for _ in range(count)]
    columns = [y] + sorted(adj[y])
    costs = [[distance(u, v) for v in columns] for u in rows]

    @lru_cache(maxsize=None)
    def minimum(remaining):
        i = denominator - sum(remaining)
        if i == denominator:
            return 0
        return min(costs[i][j] + minimum(remaining[:j] + (count - 1,) +
                                           remaining[j + 1:])
                   for j, count in enumerate(remaining) if count)

    return denominator - minimum(tuple(counts(y))), denominator


def verify(size=12, lazy=True):
    adj = staircase(size)
    result = Counter()
    for x in sorted(adj):
        for y in sorted(adj[x]):
            if x < y:
                slack, denominator = transport_slack(adj, x, y, lazy)
                if slack < 0:
                    raise ValueError(f'negative curvature at {x}, {y}')
                result[slack, denominator] += 1
    print(f'{len(adj)} vertices and {sum(result.values())} edges')
    print(f'{sum(n for (s, _), n in result.items() if not s)} zero-curvature edges')
    print(f'Counts by (slack, denominator) = {dict(sorted(result.items()))}')


if __name__ == '__main__':
    print("Half-lazy walk")
    verify()
    print("Nonlazy walk")
    verify(lazy=False)
