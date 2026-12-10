"""Finite consistency checks for the component dichotomy and matching bound.

Uses only the Python standard library. These tests are not the proof.
"""
from collections import Counter
from itertools import combinations, product
from random import Random
from functools import lru_cache


def component_labels():
    # 0 represents a null label, which never supplies agreement.
    types = [t for t in product(range(4), repeat=3) if any(t)]
    adj = {u: {v for v in types if u != v and
               any(a and a == b for a, b in zip(u, v))} for u in types}

    def cliques(selected, maybe, excluded):
        if not (maybe or excluded):
            yield selected
            return
        pivot = max(maybe | excluded, key=lambda u: len(adj[u] & maybe))
        for u in sorted(maybe - adj[pivot]):
            yield from cliques(selected + [u], maybe & adj[u], excluded & adj[u])
            maybe.remove(u)
            excluded.add(u)

    families = Counter()
    for f in cliques([], set(types), set()):
        common = set.intersection(*(set((i, t[i]) for i in range(3)
                                         if t[i]) for t in f))
        if common:
            families["universal"] += 1
        elif any(all(sum(a and a == t[i] for i, a in enumerate(main)) >= 2
                     for t in f) for main in product(range(1, 4), repeat=3)):
            families["three-component"] += 1
        else:
            assert len(f) == 4, f
            assert all(all(t) for t in f), f
            assert all(sorted(Counter(t[i] for t in f).values()) == [2, 2]
                       for i in range(3)), f
            assert all(sum(a == b for a, b in zip(u, v)) == 1
                       for u, v in combinations(f, 2)), f
            families["split"] += 1
    return dict(families)


def graphs(n, edges):
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def cc(adj, first, visited):
    sides = {first: 0}
    queue = [first]
    bip = True
    for v in queue:
        for u in adj[v]:
            if u not in sides:
                sides[u] = 1 - sides[v]
                queue.append(u)
            elif sides[u] == sides[v]:
                bip = False
    visited.update(queue)
    return set(queue), bip


def maximum_matching(adj):
    # Edmonds' alternating forest with odd-blossom contraction.
    n = len(adj)
    mate = [-1] * n
    for root in range(n):
        if mate[root] != -1:
            continue
        parent = [-1] * n
        base = list(range(n))
        queue = [root]
        used = {root}
        endpoint = -1
        for v in queue:
            for u in sorted(adj[v]):
                if base[v] == base[u] or mate[v] == u:
                    continue
                if u == root or (mate[u] != -1 and parent[mate[u]] != -1):
                    chain = set()
                    a, b = v, u
                    while True:
                        a = base[a]
                        chain.add(a)
                        if mate[a] == -1:
                            break
                        a = parent[mate[a]]
                    while base[b] not in chain:
                        b = parent[mate[base[b]]]
                    center = base[b]
                    blossom = set()
                    for x, y in ((v, u), (u, v)):
                        while base[x] != center:
                            blossom.update((base[x], base[mate[x]]))
                            parent[x] = y
                            y = mate[x]
                            x = parent[mate[x]]
                    for x in range(n):
                        if base[x] in blossom:
                            base[x] = center
                            if x not in used:
                                used.add(x)
                                queue.append(x)
                elif parent[u] == -1:
                    parent[u] = v
                    if mate[u] == -1:
                        endpoint = u
                        break
                    w = mate[u]
                    if w not in used:
                        used.add(w)
                        queue.append(w)
            if endpoint != -1:
                break
        v = endpoint
        while v != -1:
            p = parent[v]
            next_v = mate[p] if p != -1 else -1
            if p != -1:
                mate[v] = p
                mate[p] = v
            v = next_v
    assert all(v in adj[u] and mate[v] == u
               for u, v in enumerate(mate) if v != -1)
    return sum(v != -1 for v in mate) // 2


def check_matching(rng):
    for n in range(3, 10):
        for _ in range(100):
            adj = graphs(n, [(u, v) for u, v in combinations(range(n), 2)
                             if rng.random() < 0.4])

            @lru_cache(None)
            def dp(mask):
                if not mask:
                    return 0
                low = mask & -mask
                v = low.bit_length() - 1
                mask ^= low
                return max([dp(mask)] + [1 + dp(mask ^ (1 << u))
                                         for u in adj[v] if mask >> u & 1])

            assert dp((1 << n) - 1) == maximum_matching(adj)


def eligible_matching(n, edges):
    components = []
    for c in range(3):
        adj = graphs(n, [(u, v) for u, v, w in edges if w == c])
        visited = set()
        for u in range(n):
            if adj[u] and u not in visited:
                nodes, bip = cc(adj, u, visited)
                ed = [(v, w) for v in nodes for w in adj[v] if v < w]
                components.append((c, nodes, ed, bip))
    best = 0
    for _, _, ed, bip in components:
        if not bip:
            best = max(best, maximum_matching(graphs(n, ed)))
    for (c, a, g, bg), (d, b, h, bh) in combinations(components, 2):
        if c != d and a & b:
            f = graphs(n, g + h)
            _, bip = cc(f, min(a & b), set())
            if not bg or not bh or not bip:
                best = max(best, maximum_matching(f))
    return best


def coloured_sample(rng, mode, n, missings):
    types = [rng.randrange(4) for _ in range(n)]
    # For split: the 3 perfect matchings of K_4 are indexed by XOR-1.
    # For three component: type i<3 excludes main colour i; type 3
    # is the common class. Internal patterns vary arbitrarily.
    skew = [0.1 + rng.random() ** 3 for _ in range(3)]
    fill = [rng.randrange(3) for _ in range(4)]
    pairs = list(combinations(range(n), 2))
    skip = set(rng.sample(pairs, missings))
    edges = []
    for u, v in pairs:
        if (u, v) in skip:
            continue
        a, b = types[u], types[v]
        if mode == "split" and a != b:
            c = (a ^ b) - 1
        elif mode == "three-component" and a != b:
            c = rng.choice([i for i in range(3) if i not in (a, b)])
        elif a == b and rng.random() < 0.6:
            c = fill[a]
        else:
            c = rng.choices(range(3), weights=skew)[0]
        edges.append((u, v, c))
    return edges


if __name__ == "__main__":
    print("Maximal intersecting triple families:", component_labels())
    rng = Random(260703243)
    check_matching(rng)
    print("Matching implementation agrees with 700 exact subset-DP checks.")
    for mode in ("split", "three-component", "unrestricted"):
        worst = {}
        for n in (12, 21, 33):
            for m in (0, n // 2):
                k = min(eligible_matching(n, coloured_sample(rng, mode, n, m))
                        for _ in range(100))
                worst[(n, m)] = k
                assert k >= n // 3 - (0 if m == 0 else 1), (mode, n, m, k)
        print(mode, "minimum observed matching by (vertices, missing):", worst)
    print("Checked 1,800 colourings, including 900 near-complete.")
