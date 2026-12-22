"""Sanity check (not part of the proof) for Theorem A with Y = l_2, C_j = 2^j.
Run: python check.py     Expected: distances tend to 0; degree of a sample boundary field is 1."""
import math
def dist(v, y):
    """distance of v to the orthogonal complement of Cy, for finitely supported y, |y|_1=1 (dict index->value)"""
    m = max(abs(a) * 2.0 ** j for j, a in y.items())
    cy = {j: a * 2.0 ** j / m for j, a in y.items()}
    return abs(sum(v.get(j, 0) * a for j, a in cy.items())) / math.sqrt(sum(a * a for a in cy.values()))
v = {1: 1.0, 2: -3.0, 3: 0.5}
print("mass escapes, limit inactive, v arbitrary:")
for n in (5, 10, 20, 40):
    print(n, dist(v, {1: .5, 2: .25, n: .25}), dist(v, {1: 1 - 1 / n, n: 1 / n}))
print("limit y=(1/2,1/2) active, v=(2,-1) orthogonal to Cy=(2^1/2,2^2/2):")
w = {1: 2.0, 2: -1.0}
for n in (5, 10, 20, 40):
    t = 2.0 ** (-n)          # keeps |Cy| bounded with a non-vanishing far component
    print(n, dist(w, {1: .5, 2: .5 - t, n: t}))
print("degree on the boundary of the l_1 disc (N=2) of a nonzero field orthogonal to Cy:")
M, tot, prev = 4000, 0.0, None
for i in range(M + 1):
    a = 2 * math.pi * i / M
    x, y = math.cos(a), math.sin(a); s = abs(x) + abs(y); x, y = x / s, y / s
    g = (-4 * y, 2 * x)
    th = math.atan2(g[1], g[0])
    if prev is not None:
        d = th - prev
        tot += (d + math.pi) % (2 * math.pi) - math.pi
    prev = th
print(round(tot / (2 * math.pi)))
