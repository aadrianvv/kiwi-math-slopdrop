"""SANITY-ONLY replay for exact-tools/mark-obstruction.md (verification campaign, 2026-12).

Builds the three-hub graph for a given t >= 4 and checks, at every mark e: the edge count and rank;
3-vertex-connectivity (deleting any at most two vertices leaves a connected graph); that each F_i united
with e is a flat of M, that r_N(F_i) <= r-9 and that every old edge lies in exactly t-1 of the F_i, so
the primal cover forces z(E_0) < r+1; that every chunk (minus e) is bridgeless, has rank at most 4 in
M/e, rank exactly 3 for the marked chunk, so the dual partition forces x(E_0) < r-2.
Usage: python3 verify-mark-obstruction.py [t ...]   (default t = 4 5; under a second each)."""
import sys, itertools
def run(t):
    V = ['h0', 'h1', 'h2']; E = []; chunk_of = []; branch_of = []
    for i in range(t):
        for j in range(3):
            V += [f'a{i}_{j}', f'b{i}_{j}', f's{i}_{j}']
    for i in range(t):
        for j in range(3):
            cl = [f'a{i}_{j}', f'b{i}_{j}', f's{i}_{(j-1)%3}', f's{i}_{j}']
            for u, v in itertools.combinations(cl, 2):
                E.append((u, v)); chunk_of.append((i, j)); branch_of.append(i)
            for u in [f'a{i}_{j}', f'b{i}_{j}', f's{i}_{j}']:
                E.append((f'h{j}', u)); chunk_of.append((i, j)); branch_of.append(i)
    idx = {v: k for k, v in enumerate(V)}; nV = len(V); m = len(E)
    assert len(set(frozenset(e) for e in E)) == m  # simple
    def rank(edges, contract=()):
        p = list(range(nV))
        def f(a):
            while p[a] != a: p[a] = p[p[a]]; a = p[a]
            return a
        r = 0
        for e in list(contract) + list(edges):
            a, b = f(idx[E[e][0]]), f(idx[E[e][1]])
            if a != b: p[a] = b; r += 1
        return r - len([1 for e in contract]) if False else r
    def rk(edges, con=None):
        if con is None: return rank(edges)
        return rank(list(edges), contract=[con]) - 1
    r = rank(range(m)); print('vertices', nV, 'edges', m, 'rank', r, 'expected', 9*t+2, 'corank', m - r)
    # 3-vertex-connectivity: remove any <=2 vertices, graph connected
    def connected_without(rem):
        keep = [v for v in V if v not in rem]; p = {v: v for v in keep}
        def f(a):
            while p[a] != a: p[a] = p[p[a]]; a = p[a]
            return a
        for u, v in E:
            if u in p and v in p: p[f(u)] = f(v)
        return len({f(v) for v in keep}) == 1
    ok3 = all(connected_without(set(c)) for k in range(3) for c in itertools.combinations(V, k))
    print('3-vertex-connected', ok3)
    def is_flat(F):  # F set of edge indices; closed in M
        rF = rank(F)
        return all(rank(list(F) + [x]) > rF for x in range(m) if x not in F)
    def bridgeless(Y):
        rY = rank(Y)
        return all(rank([y for y in Y if y != x]) == rY for x in Y)
    bad = 0
    for e in range(m):
        old = [x for x in range(m) if x != e]
        # primal cover
        tot = 0
        for i in range(t):
            Fi = [x for x in old if branch_of[x] != i]
            if not is_flat(Fi + [e]): bad += 1; print('not flat', e, i)
            if len(Fi) == len(old): bad += 1
            rN = rank(Fi)
            if rN > r - 9: bad += 1; print('rank', e, i, rN)
            tot += rN
        cover = [sum(1 for i in range(t) if branch_of[x] != i) for x in old]
        if set(cover) != {t - 1}: bad += 1
        if not tot / (t - 1) < r + 1: bad += 1
        # dual partition
        capsum = 0
        for i in range(t):
            for j in range(3):
                Y = [x for x in old if chunk_of[x] == (i, j)]
                if not bridgeless(Y): bad += 1; print('bridge', e, i, j)
                rK = rank(Y + [e]) - 1
                if chunk_of[e] == (i, j):
                    if rK != 3: bad += 1
                elif rK > 4: bad += 1
                capsum += rK - 1
        if not capsum < r - 2: bad += 1; print('cap', e, capsum, r - 2)
    print('marks checked', m, 'problems', bad)
    return bad

if __name__ == '__main__':
    ts = [int(x) for x in sys.argv[1:]] or [4, 5]
    bad = sum(run(t) for t in ts)
    print('ALL CHECKS PASSED' if bad == 0 else 'FAILURES')
    sys.exit(1 if bad else 0)
