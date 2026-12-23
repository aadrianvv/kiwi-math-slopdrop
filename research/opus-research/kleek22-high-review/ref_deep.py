#!/usr/bin/env python3
"""Lemmas 3, 4 and the claim of Section 6 on configurations built to have LONG paths (l >= 2) and unique finite vertices.
The points need not be in convex position (these steps do not use it).  Points are sparse affine combinations of an affine
basis plus perturbations at scales t..t^3.  After the maximal partition (B, C) is found, the origin e is put, when possible, at
a random interior point of the simplex conv(B - x) (so alpha_x = 0, support n) that is interior to conv of all standard parts;
then one of the exchanged systems must have alpha'_w != 0, or a negative coefficient, or support <= n-1.
usage: ref_deep.py n count seed [chain]
chain (n even): B = {x} + pairs (x_j, x_j'), C = {i} + pairs near p_j; p_j lies on the line of the NEXT pair, and p_j's two members differ
by t^k (x_j - x_j').  Then x_j -> pair j -> x_{j+1} -> ... -> x, which gives paths of length up to n/2; random extra terms are added."""
import sys, random, itertools, collections
from ref_charts import *
def pts(n, rng):
    N = 2*n+2; V = [[fmpq(1)]+[fmpq(int(i == j)) for j in range(1, n+1)] for i in range(n+1)]   # affine basis
    def sparse():
        J = rng.sample(range(n+1), rng.choice([1, 1, 2, 2, 3])); c = [rng.choice([1, 1, 2, -1, -2, 3]) for _ in J]; s = sum(c)
        return [sum(fmpq(a, s)*V[j][i] for a, j in zip(c, J)) for i in range(n+1)] if s else sparse()
    P = [sparse() for _ in range(rng.randint(2, max(2, n)))]; out = [list(v) for v in V]
    cl = [p for p in P]+[rng.choice(P) for _ in range(n+1-len(P))]; free = list(range(n+1)); rng.shuffle(free)
    for i, p in enumerate(cl):                       # cluster member: position p moved by t^k along v_a - v_b
        q = list(p)
        if i >= len(P) or rng.random() < .3:
            for _ in range(rng.choice([1, 1, 2])):
                a, b = rng.sample(range(n+1), 2); s = rng.choice([1, -1, 2])*t**rng.randint(1, 3)
                q = [x+s*(y-z) for x, y, z in zip(q, V[a], V[b])]
        out.append(q)
    dens = rng.choice([0, .3, 1, 1])                  # generic perturbation at scale t^5 or t^6 removes exact dependencies
    for q in out:
        for j in range(1, n+1):
            if rng.random() < dens: q[j] += rng.randint(-9, 9)*t**rng.randint(5, 6)
    rng.shuffle(out); return out
def chain(n, rng):
    V = [[fmpq(1)]+[fmpq(int(i == j)) for j in range(1, n+1)] for i in range(n+1)]; m = n//2
    comb = lambda d: [sum(fmpq(a)*V[j][q] for j, a in d.items())/sum(d.values()) for q in range(n+1)]
    pr = lambda j: (2*j-1, 2*j)                       # j = 1..m ; index 0 is x ; pair m is next to x
    def lin(J, extra):
        while True:
            d = {j: rng.choice([1, 2, 3, -1]) for j in J}
            if rng.random() < extra: j = rng.randrange(n+1); d[j] = d.get(j, 0)+rng.choice([1, -1])
            if sum(d.values()): return comb(d)
    out = [list(v) for v in V]; w = rng.choice([0, 0, .3])
    out.append(lin(list(pr(1))+([0] if rng.random() < .5 else []), w))
    for j in range(1, m+1):
        p = lin(pr(j+1) if j < m else (0,), w); a, b = pr(j); s = rng.choice([1, 2, -1])*t**rng.randint(1, 3)
        out += [p, [x+s*(y-z) for x, y, z in zip(p, V[a], V[b])]]
    if rng.random() < .5:
        for q in out:
            for j in range(1, n+1): q[j] += rng.randint(-9, 9)*t**rng.randint(7, 9)
    rng.shuffle(out); return out
n, cnt, seed = map(int, sys.argv[1:4]); mk = chain if len(sys.argv) > 4 else pts; rng = random.Random(seed); st = collections.Counter()
for _ in range(cnt):
    H = mk(n, rng); W = range(2*n+2); best = None
    for B in itertools.combinations(W, n+1):
        if zero(det([H[i] for i in B])): continue
        C = [i for i in W if i not in B]; d = abs(det([H[i] for i in C]))
        if d == 0: best = 0; break
        if best is None or d > best[0]: best = (d, list(B), C)
    if best == 0: st['dependent C'] += 1; continue
    _, B, C = best
    be = {x: dict(zip(C, r)) for x, r in zip(B, coords([H[y] for y in C], [H[x] for x in B]))}
    ka = {y: dict(zip(B, r)) for y, r in zip(C, coords([H[x] for x in B], [H[y] for y in C]))}
    nm = {x: max(abs(v) for v in be[x].values()) for x in B}; F = [x for x in B if fin(nm[x])]; Inf = [x for x in B if x not in F]
    ax = {x: [y for y in C if not zero(be[x][y]/nm[x])] for x in B}; ay = {y: [x for x in B if not zero(ka[y][x])] for y in C}
    Z = set(Inf)
    while True:
        s2 = {x for x in Z if any(q in Z for y in ax[x] for q in ay[y])}
        if s2 == Z: break
        Z = s2
    assert not Z and F, 'Lemma 3'
    st['finite rows %d' % len(F)] += 1
    if len(F) > 1: continue
    x = F[0]; dist = {x: 0}; q = [x]
    for v in q:
        for z in B:
            if z not in dist and any(v in ay[y] for y in ax[z]): dist[z] = dist[v]+1; q.append(z)
    assert len(dist) == n+1
    def paths(z):
        if z == x: yield [], []; return
        for y in ax[z]:
            for v in ay[y]:
                if dist[v] == dist[z]-1:
                    for a, b in paths(v): yield [z]+a, [y]+b
    sysl = []
    for z in Inf:
        for xs, ys in itertools.islice(paths(z), 30):
            for i in C:
                if z not in ay[i]: continue
                J = xs+[x]; M = [b for b in B if b not in J]+[i]+ys[:-1]; assert len(set(M)) == n and i not in ys
                X = [w for w in W if w not in M]; r = relation([H[w] for w in X]); ok = [w for w in (x, ys[-1]) if not zero(r[X.index(w)])]
                assert ok, 'Lemma 4 relation'
                for w in ok: assert not zero(det([H[q] for q in M+[w]])), 'Lemma 4 bar-basis'
                st['Lemma 4, l=%d' % len(ys)] += 1; sysl.append(M+[ok[0]])
    # Section 6
    for _ in range(3):
        c = [rng.randint(1, 4) for _ in range(n)]; s = sum(c); Bx = [b for b in B if b != x]
        e = [sum(fmpq(a, s)*H[b][j] for a, b in zip(c, Bx)) for j in range(n+1)]
        if not interior([[a-b for a, b in zip(h[1:], e[1:])] for h in H], n): continue
        st['Section 6 tested, max l=%d' % max(dist.values())] += 1; good = 0
        for B2 in sysl:
            a = coords([H[b] for b in B2], [e])[0]
            if a[-1] != 0 or min(a) < 0 or sum(v > 0 for v in a) <= n-1: good = 1; break
        assert good, 'Section 6 claim'
        break
print('n=%d: %d configurations, 0 failures; %s' % (n, cnt, dict(sorted(st.items()))), flush=True)
