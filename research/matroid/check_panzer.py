"""Finite check via Panzer 3.5, 3.6 and (3.7). Python 3, no dependencies."""
from itertools import combinations, product


def partitions(size):
    if size == 0:
        yield ()
        return
    for blocks in partitions(size - 1):
        yield blocks + ((size - 1,),)
        for i, block in enumerate(blocks):
            yield blocks[:i] + (block + (size - 1,),) + blocks[i+1:]


def cyclic_flats(size, edges):
    """Enumerate induced connected bridgeless blocks without using the table."""
    good = {}
    for j in range(1, size + 1):
        for block in combinations(range(size), j):
            internal = frozenset(e for e in edges if set(e) <= set(block))
            # Every proper nonempty cut inside the block has at least two edges.
            if all(sum((u in cut) != (v in cut) for u, v in internal) >= 2
                   for k in range(1, j) for cut in combinations(block[1:], k)):
                good[block] = internal
    flats = {}
    for blocks in partitions(size):
        if all(block in good for block in blocks):
            union = frozenset().union(*(good[block] for block in blocks))
            flats[union] = size - len(blocks)
    return flats


def prepare(size, edges):
    rank = cyclic_flats(size, edges)
    flats = sorted(rank, key=len)
    assert flats[0] == frozenset() and flats[-1] == edges
    incoming = {f: {} for f in flats}
    for i, f in enumerate(flats):
        mu = {f: 1}
        for g in flats[i+1:]:
            if f < g:
                mu[g] = -sum(val for h, val in mu.items() if h < g)
                if mu[g]:
                    incoming[g][f] = -mu[g]
    return rank, incoming


def chain_value(rank, incoming, edges, t):
    """Sum over Schubert chains dynamically at the selected integer t."""
    width = len(edges) - rank[edges]
    states = {frozenset(): [1] * width}  # first row, all east runs
    for g, predecessors in incoming.items():
        if not g:
            continue
        total = [0] * width
        for f, weight in predecessors.items():
            row = states[f]
            for _ in range(rank[g] - max(1, rank[f])):
                # One north or diagonal step followed by any number of east steps.
                nxt = [row[0]]
                for i in range(1, width):
                    nxt.append(nxt[-1] + row[i] + t * row[i-1])
                row = nxt
            start = 0 if g == edges else len(g) - rank[g]
            for i in range(start, width):
                total[i] += weight * row[i]
        states[g] = total
    return t * states[edges][-1]


if __name__ == "__main__":
    for n in range(2, 7):
        for s in (0, 1):
            if n == 2 and s == 0:
                continue
            edges = frozenset(product(range(3), range(3, 3 + n)))
            if s:
                edges |= frozenset(combinations(range(3), 2))
            rank, incoming = prepare(n + 3, edges)
            # Both polynomials have degree at most the rank. Enough evaluations
            # for equality as polynomials, including the zero at the origin.
            for t in range(rank[edges] + 1):
                expected = t * (n*t*t + n*t + t + 2) * (2+t)**(n-1)
                expected -= 3 * (1-s) * t * (1+t)**(n+1)
                got = chain_value(rank, incoming, edges, t)
                assert got == expected, (s, n, t, got, expected)
            print(f"PASS n={n}, s={s}, {len(rank)} cyclic flats")
