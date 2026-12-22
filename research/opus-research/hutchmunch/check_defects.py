"""Exact (integer) checks for STATUS.md.  Run: python3 check_defects.py   (needs networkx)

1. Curvature of simple modifications of planar lattices: which walls / dislocations
   have a negatively curved edge.
2. The staircase graph: all relevant edges have W1 <= 1; transport flow phi_e computed by
   integral min-cost flow; the identity dPu = phi du; number of non-T-clean edges on the
   long geodesic from (-L,-1) is independent of L; the comparison P_x(A) >= P_y(A).
"""
import itertools, networkx as nx
from collections import deque
from fractions import Fraction as Fr

def bfs(G, s, r=10**9):
    d = {s: 0}; q = deque([s])
    while q:
        u = q.popleft()
        if d[u] == r: continue
        for v in G[u]:
            if v not in d: d[v] = d[u] + 1; q.append(v)
    return d

def flow(G, x, y):
    """optimal flow phi with div phi = N(P_x-P_y), N=2 deg x deg y. Returns N,{directed edge:int}."""
    a, b = len(G[x]), len(G[y]); N = 2*a*b; m = {}
    def add(z, c): m[z] = m.get(z, 0) + c
    add(x, a*b); add(y, -a*b)
    for z in G[x]: add(z, b)
    for z in G[y]: add(z, -a)
    # an optimal path between the two supports has length <=3, so stays within distance 2 of {x,y}
    ball = set(bfs(G, x, 2)) | set(bfs(G, y, 2)); F = nx.DiGraph()
    for z in ball: F.add_node(z, demand=-m.get(z, 0))
    for z in ball:
        for w in G[z]:
            if w in ball: F.add_edge(z, w, weight=1)
    fd = nx.min_cost_flow(F)
    phi = {(p, q): c for p in fd for q, c in fd[p].items() if c}
    div = {z: 0 for z in ball}
    for (p, q), c in phi.items(): div[p] += c; div[q] -= c
    assert all(div[z] == m.get(z, 0) for z in ball)
    return N, phi

def curv(G, x, y):
    N, phi = flow(G, x, y); return Fr(N - sum(phi.values()), N)

def lattice(diag, n=7):
    G = nx.Graph(); R = range(-n, n+1)
    for i in R:
        for j in R:
            if i < n: G.add_edge((i, j), (i+1, j))
            if j < n: G.add_edge((i, j), (i, j+1))
            if i < n and j < n and diag(i, j): G.add_edge((i, j), (i+1, j+1))
    return G

def dislocation(m=8):
    G = nx.Graph()
    for j in range(-m, m+1):
        for k in range(-2*m, 2*m+1):
            G.add_edge((j, k), (j, k+1))
            ups = [k, k+1]
            if j == 0 and k == 0: ups = [0, 1, 2]
            if j == 0 and k > 0: ups = [k+1, k+2]
            for u in ups: G.add_edge((j, k), (j+1, u))
    return G

def staircase(L):
    n = L + 8
    V = {(i, j) for j in range(0, n+1) for i in range(-n, j+3)} | {(i, -1) for i in range(-n, 1)}
    G = nx.Graph()
    for (i, j) in V:
        for w in ((i+1, j), (i, j+1)):
            if w in V: G.add_edge((i, j), w)
    G.add_edge((0, -1), (1, 0)); return G

print('--- lattice modifications: number of negative edges near the origin, minimum curvature')
tests = {'square lattice': lattice(lambda i, j: False), 'triangular lattice': lattice(lambda i, j: True),
 'one extra diagonal': lattice(lambda i, j: i == j == 0),
 'triangular|square, wall along the diagonal': lattice(lambda i, j: i <= j),
 'triangular|square, wall along a row': lattice(lambda i, j: j >= 0),
 'one row of diagonals': lattice(lambda i, j: j == 0),
 'one line of consecutive diagonals': lattice(lambda i, j: i == j),
 'triangular lattice with a 7-5 dislocation': dislocation()}
for name, G in tests.items():
    core = bfs(G, (0, 0), 3)
    k = [curv(G, *e) for e in G.edges() if e[0] in core and e[1] in core]
    print(f'{name:45s} negative {sum(c < 0 for c in k):3d} of {len(k):3d}, min {min(k)}')

print('--- staircase: non-T-clean edges on the geodesic of length 2L+1 from (-L,-1) via (0,-1)->(1,0) to (1,L)')
for T in (1, 2, 3):
    for L in (8, 14, 20):
        G = staircase(L); o = (-L, -1); f = bfs(G, o)
        path = [(i, -1) for i in range(-L, 1)] + [(1, j) for j in range(0, L+1)]
        assert all(f[v] == t for t, v in enumerate(path))
        cache = {}
        def phi(e):
            if e not in cache:
                N, p = flow(G, *e); assert sum(p.values()) <= N       # W1 <= 1
                Pf = lambda v: Fr(f[v], 2) + Fr(sum(f[w] for w in G[v]), 2*len(G[v]))
                assert Pf(e[1]) - Pf(e[0]) == Fr(sum(c*(f[q]-f[p_]) for (p_, q), c in p.items()), N)
                cache[e] = (N, p)
            return cache[e]
        bad = []
        for e in zip(path, path[1:]):
            reach = {e}; front = {e}; ok = True
            for s in range(T):
                new = set()
                for g in front:
                    N, p = phi(g)
                    if sum(p.values()) < N: ok = False                  # mass sent to the cemetery
                    new |= set(p) - reach
                if any(f[q] - f[p_] != 1 for p_, q in new): ok = False
                if not ok: break
                reach |= new; front = new
            if not ok: bad.append(e); continue
            # comparison P_x(A) >= P_y(A) for sets A closed under going down along `reach`
            x, y = e; verts = {v for g in reach for v in g} | set(G[x]) | set(G[y])
            P = lambda v, A: Fr(v in A, 2) + Fr(sum(w in A for w in G[v]), 2*len(G[v]))
            for z in verts:
                A = {z}; stack = [z]
                while stack:
                    q = stack.pop()
                    for p_, q_ in reach:
                        if q_ == q and p_ not in A: A.add(p_); stack.append(p_)
                assert P(x, A) >= P(y, A)
        print(f'T={T} L={L:2d}: {len(bad)} non-clean of {len(path)-1}; bound T(4D^2)^T = {T*64**T}; {bad}')

print('--- integer heat flow h -> h + 1{Laplacian h > 0} on Z from |x|: value at 0')
M = 600; h = [abs(x) for x in range(-M, M+1)]; out = {}        # boundary cannot reach 0 in 256 steps
for t in range(1, 257):
    h = [h[i] + (0 < i < 2*M and h[i-1] + h[i+1] > 2*h[i]) for i in range(2*M+1)]
    if t in (4, 16, 64, 256): out[t] = h[M]
print(out)
