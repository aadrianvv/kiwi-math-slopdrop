#!/usr/bin/env python3
"""Replay square expansion, cubic cuts, and the Tutte count on small plane maps."""
from itertools import combinations, permutations, product


def blocks(vertices, edges):
    adj = {v: [] for v in vertices}
    for u,v in edges:
        adj[u].append(v)
        adj[v].append(u)
    visited = set()
    sizes = []
    for v in adj:
        if v in visited:
            continue
        queue = [v]
        visited.add(v)
        for u in queue:
            for t in adj[u]:
                if t not in visited:
                    queue.append(t)
                    visited.add(t)
        sizes.append(len(queue))
    return sizes


def plane_rotations(n, edges):
    # Rotation systems on the oriented sphere by Euler characteristic.
    orders = []
    for v in range(n):
        S = [e for e,edge in enumerate(edges) if v in edge]
        orders.append([(S[0],)+p for p in permutations(S[1:])])
    for rotation in product(*orders):
        successor = {(v,e):(sum(edges[e])-v,e)
                     for v,order in enumerate(rotation) for e in order}
        turn = {(v,e):(v,order[(i+1)%len(order)])
                for v,order in enumerate(rotation) for i,e in enumerate(order)}
        faces = 0
        unseen = set(turn)
        while unseen:
            faces += 1
            u = next(iter(unseen))
            while u in unseen:
                unseen.remove(u)
                u = turn[successor[u]]
        if n-len(edges)+faces == 2:
            yield rotation


def expansion(edges, rotation):
    def port(v,i,sign):
        return 4*i+2*edges[i].index(v)+sign
    G = []
    for i,edge in enumerate(edges):
        for v,w in product(edge,repeat=2):
            G.append((port(v,i,0),port(w,i,1)))
    for v,order in enumerate(rotation):
        for i,j in zip(order, order[1:]+order[:1]):
            G.append((port(v,i,0),port(v,j,1)))
    return G


def check_graph(G):
    n = 2*len(G)//3
    assert len(set(G)) == len(G)
    assert all(x%2 == 0 and y%2 == 1 for x,y in G)
    assert all(sum(v in e for e in G) == 3 for v in range(n))
    # Every disconnection after deleting at most three edges isolates one vertex.
    for k in range(1,4):
        for removed in combinations(G,k):
            sizes = sorted(blocks(range(n),set(G)-set(removed)))
            assert sizes == [n] or (k == 3 and sizes == [1,n-1])


def colors(G):
    n = 2*len(G)//3
    mask = [0]*n
    # Fix all three colors at 0, and later multiply by 6.
    rest = [e for e in G if 0 not in e]
    for e,c in zip([e for e in G if 0 in e], (1,2,4)):
        mask[0] |= c
        mask[sum(e)] |= c
    def dfs(rest):
        if not rest:
            return 1
        e = max(rest, key=lambda a: (mask[a[0]]|mask[a[1]]).bit_count())
        u,v = e
        answer = 0
        for c in (1,2,4):
            if (mask[u]|mask[v]) & c:
                continue
            mask[u] |= c
            mask[v] |= c
            answer += dfs(rest-{e})
            mask[u] ^= c
            mask[v] ^= c
        return answer
    return 6*dfs(set(rest))


def tutte(n, edges):
    answer = 0
    for k in range(len(edges)+1):
        for A in combinations(edges,k):
            c = len(blocks(range(n), A))
            answer += 3**(2*c-1+k-n)
    return answer


def cases():
    for m in range(2,7):
        yield 2, ((0,1),)*m
    for n in range(3,6):
        seen = set()
        for m in range(n,min(7,n*(n-1)//2)+1):
            for E in combinations(combinations(range(n),2),m):
                if any(len(blocks(set(range(n))-{u}, [e for e in E if u not in e])) != 1
                       for u in range(n)):
                    continue
                key = min(tuple(sorted(tuple(sorted((P[i],P[j]))) for i,j in E))
                          for P in permutations(range(n)))
                if key not in seen:
                    seen.add(key)
                    yield n,E


if __name__ == "__main__":
    total = maps = 0
    for n,E in cases():
        expected = 3*tutte(n,E)
        for i,rotation in enumerate(plane_rotations(n,E)):
            G = expansion(E,rotation)
            assert all(x%2 == 0 and y%2 == 1 for x,y in G)
            assert colors(G) == expected
            if i == 0:
                check_graph(G)
            maps += 1
        total += 1
    print(total,"plane graph cases, all",maps,"sphere rotations passed")

