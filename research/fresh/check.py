"""Supplementary exact checks. Run with Python 3 and SymPy."""
from math import gcd, lcm

import sympy as sp

m, y = sp.symbols("m y")
r = -m / (m + 1)
P = -y**2 / (1 + y)
d = (m + (m+1)*y) * (m+1+m*y) / (1+y)**2
rows = sp.Matrix([[(P - m*y**(-2*j)).subs(y, z) for j in (0, 1)]
                  for z in (r, 1/r)])
det = sp.factor(rows.det())
assert det.subs(m, 2) == sp.Rational(275, 108)
h = det.as_numer_denom()[0]
coeffs = []
for j in (0, 1):
    func = sp.cancel((1-y**2) * (P-m*y**(-2*j)) / d)
    u, v = (sp.cancel(func*(y-z)).subs(y, z) for z in (r, 1/r))
    C = sp.expand(sp.cancel(func-u/(y-r)-v/(y-1/r)))
    a = sp.factor(sp.Poly(sp.cancel(y**2*C), y).nth(2) - u/r)
    b = sp.factor(u/r - v*r)
    coeffs.append((a, b))
assert sp.Matrix(coeffs).subs(m, 2) == sp.Matrix([[-567, 215], [81, 335]]) / 1296
print("Rational specializations checked.")


def primitive_count(n, arcs):
    L = sp.zeros(n)
    for i, j in arcs:
        L[i, i] += 1
        L[j, i] -= 1
    vec, = L.nullspace()
    vec *= lcm(*(int(x.q) for x in vec))
    assert min(vec) > 0 and gcd(*map(int, vec)) == 1 and L*vec == sp.zeros(n, 1)
    return list(map(int, vec))


for k in range(3, 21):
    n = 2*k + 1
    N = k**n + (k+1)**n
    D = N // n
    arcs = {(i, (i+j) % n) for i in range(n) for j in range(1, k+1)}
    arcs.remove((0, 1))
    arcs.add((1, 0))
    f = primitive_count(n, arcs)
    assert n * (f[0]+f[1]) % D == 0
    arcs = [(i, n+j) if (j-i) % n < k and (i, j) not in ((0, 0), (0, 1))
            else (n+j, i) for i in range(n) for j in range(n)]
    f = primitive_count(2*n, arcs)
    S = [f[0]+f[n+j] for j in (0, 1)]
    assert int(h.subs(m, k))*gcd(*S) % D == 0
    Z = sp.Rational((k+1)**n, N)
    R = [(a+b*Z).subs(m, k) for a, b in coeffs]
    assert S[0]-S[1] == R[0]*S[0]+R[1]*S[1]
print("Both graph families checked for odd n from 7 to 41.")


def check_schedule(n, arcs):
    """Replay the monotone schedule and simulate one full return."""
    incoming = [[j for j, k in arcs if k == i] for i in range(n)]
    d = [sum(j == i for j, k in arcs) for i in range(n)]
    r = primitive_count(n, arcs)
    R = max(r)
    f = [[p*t//R for t in range(R)] for p in r]
    while True:
        new = [row[:] for row in f]
        for i in range(n):
            if r[i] == R:
                continue
            for t in range(R):
                received = sum(f[j][t] for j in incoming[i])
                val = min(f[i][t]+1, received//d[i])
                new[i][(t+1) % R] = val - (r[i] if t == R-1 else 0)
        if f == new:
            break
        assert all(a <= b for u, v in zip(new, f) for a, b in zip(u, v))
        f = new
    c = []
    for i in range(n):
        row = [sum(f[j][t] for j in incoming[i])-d[i]*f[i][t] for t in range(R)]
        shift = d[i]-min(row) if r[i] == R else 0
        assert min(row)+shift >= 0
        c.append(row[0]+shift)
    start, counts = c[:], [0]*n
    for t in range(R):
        assert t == 0 or c != start
        q = [int(c[i] >= d[i]) for i in range(n)]
        counts = [x+y for x, y in zip(counts, q)]
        c = [c[i]-d[i]*q[i]+sum(q[j] for j in incoming[i]) for i in range(n)]
    assert c == start and counts == r


def reaches_all(n, arcs):
    seen = {0}
    for _ in range(n-1):
        seen |= {j for i, j in arcs if i in seen}
    return len(seen) == n


for n, expected in [(2, 1), (3, 18), (4, 1606)]:
    choices = [(i, j) for i in range(n) for j in range(n) if i != j]
    total = 0
    for mask in range(1 << len(choices)):
        arcs = [a for k, a in enumerate(choices) if mask >> k & 1]
        if reaches_all(n, arcs) and reaches_all(n, [(j, i) for i, j in arcs]):
            check_schedule(n, arcs)
            total += 1
    assert total == expected
    print(f"Checked schedules on all {total} strongly connected digraphs of order {n}.")
