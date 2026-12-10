#!/usr/bin/env python3
"""Exhaustively certify the small bases; no third-party packages."""
from collections import deque
from itertools import combinations

def check(n, edges, targets, witnesses=None):
    G = [set() for _ in range(n)]
    for x, y in edges:
        G[x].add(y); G[y].add(x)
    shortest, induced = set(), set()
    dist = []
    for x in range(n):
        d = [-1]*n; d[x] = 0; q = deque([x])
        while q:
            u = q.popleft()
            for v in G[u]:
                if d[v] == -1:
                    d[v] = d[u]+1; q.append(v)
        dist.append(d)
    for x, y, z in combinations(range(n), 3):
        a,b,c = sorted([dist[x][y], dist[x][z], dist[y][z]])
        if a+b == c: shortest.add((x,y,z))
    def grow(path):
        induced.update(combinations(sorted(path), 3))
        for v in G[path[-1]]:
            if v not in path and not any(v in G[x] for x in path[:-1]):
                grow(path+[v])
    for v in range(n):
        grow([v])
    exact=[]
    for i, (forbidden,k) in enumerate(zip((induced,shortest), targets)):
        def good(s): return all(t not in forbidden for t in combinations(s,3))
        assert not any(good(s) for s in combinations(range(n),k+1))
        S=next(s for s in combinations(range(n),k) if good(s))
        if witnesses: assert good(witnesses[i]) and len(witnesses[i])==k
        exact.append(S)
    print(f"n={n} e={len(edges)} (mp,gp)={targets}; witnesses {exact}")

for a in range(3,8):
    n=a+4
    edges=[(i,(i+1)%5) for i in range(5)]+[(0,i) for i in range(5,n-1)]+[(1,n-1)]
    check(n,edges,(a,a+1))
theta=[(0,1),(0,2),(2,3),(3,4),(4,1),(0,5),(5,6),(6,7),(7,8),(8,9),(9,1),(0,10),(5,11)]
check(12,theta,(3,6),[(2,10,11),(2,4,6,9,10,11)])

# Replay several parameters of the minimum-order companion.
for a,d in [(3,1),(4,1),(4,2),(5,2),(6,3),(8,4)]:
    A=list(range(d)); B=list(range(d,2*d)); x,y=2*d,2*d+1
    n=a+d+2
    T=list(range(2*d+2,n))
    E=list(combinations(A+B,2))+[(x,y)]+[(x,u) for u in A+T]+[(y,u) for u in B+T]
    check(n,E,(a,a+d))
