"""SANITY-ONLY check for Wave 3.1 (verification campaign 2026-12).  Standard library only.

(a) For every digraph D on n <= N(q) labelled vertices (N = 4 for q = 2, N = 3 for
    q = 3, 4, 5; exhaustive matrix search makes larger cases slow), compare
      minrk_q(D) <= 2        (exhaustive search over all matrices fitting D, diagonal 1)
    with
      the directed complement of D is fairly (q+1)-colourable   (exhaustive search).
    Also checks minrk_q(D) = 1 iff D is complete.
(b) For every graph X on at most 5 vertices, checks that X is k-colourable iff the
    gadget digraph H(X) (arcs r_ab -> b, s_ab -> a, s_ab -> r_ab) is fairly
    k-colourable, for k = 3, 4 (backtracking search).
Nothing here is used by the proof; it is a finite test of the two lemmas.
"""
from itertools import combinations, product


def field(q):
    if q in (2, 3, 5):
        add = [[(a + b) % q for b in range(q)] for a in range(q)]
        mul = [[(a * b) % q for b in range(q)] for a in range(q)]
    elif q == 4:  # GF(4) = F2[w]/(w^2+w+1), element = 2-bit vector (bit0 = 1, bit1 = w)
        add = [[a ^ b for b in range(4)] for a in range(4)]

        def m(a, b):
            r = 0
            for i in range(2):
                if b >> i & 1:
                    r ^= a << i
            if r & 4:
                r ^= 0b111
            return r
        mul = [[m(a, b) for b in range(4)] for a in range(4)]
    else:
        raise ValueError
    neg = [next(b for b in range(q) if add[a][b] == 0) for a in range(q)]
    return add, mul, neg


def det3(M, add, mul, neg):
    def sub(a, b):
        return add[a][neg[b]]
    t1 = mul[M[0][0]][sub(mul[M[1][1]][M[2][2]], mul[M[1][2]][M[2][1]])]
    t2 = mul[M[0][1]][sub(mul[M[1][0]][M[2][2]], mul[M[1][2]][M[2][0]])]
    t3 = mul[M[0][2]][sub(mul[M[1][0]][M[2][1]], mul[M[1][1]][M[2][0]])]
    return add[sub(t1, t2)][t3]


def rank_le(M, r, F):
    add, mul, neg = F
    n = len(M)
    if r == 1:  # all 2x2 minors vanish
        for (i, j) in combinations(range(n), 2):
            for (k, l) in combinations(range(n), 2):
                if add[mul[M[i][k]][M[j][l]]][neg[mul[M[i][l]][M[j][k]]]]:
                    return False
        return True
    for rows in combinations(range(n), 3):
        for cols in combinations(range(n), 3):
            if det3([[M[i][j] for j in cols] for i in rows], add, mul, neg):
                return False
    return True


def minrank_le(n, arcs, r, q, F):
    free = sorted(arcs)
    for vals in product(range(q), repeat=len(free)):
        M = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for (i, j), v in zip(free, vals):
            M[i][j] = v
        if rank_le(M, r, F):
            return True
    return False


def fair_colourable(n, carcs, k):
    out = {i: [j for (a, j) in carcs if a == i] for i in range(n)}
    for col in product(range(k), repeat=n):
        if all(col[i] != col[j] for (i, j) in carcs) and \
           all(len({col[j] for j in out[i]}) <= 1 for i in range(n)):
            return True
    return False


def part_a():
    limits = {2: 4, 3: 3, 4: 3, 5: 3}
    for q, N in limits.items():
        F = field(q)
        tested = 0
        for n in range(1, N + 1):
            pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
            for mask in range(1 << len(pairs)):
                arcs = {pairs[t] for t in range(len(pairs)) if mask >> t & 1}
                carcs = [p for p in pairs if p not in arcs]
                le2 = minrank_le(n, arcs, 2, q, F)
                assert le2 == fair_colourable(n, carcs, q + 1), (q, n, arcs)
                le1 = minrank_le(n, arcs, 1, q, F) if n >= 2 else True
                assert le1 == (len(carcs) == 0), (q, n, arcs)
                tested += 1
        print(f"(a) q={q}: characterisation and rank-one criterion hold for all {tested} digraphs on <= {N} vertices")


def fair_backtrack(nv, carcs, k):
    out = {i: [] for i in range(nv)}
    inn = {i: [] for i in range(nv)}
    for (a, b) in carcs:
        out[a].append(b)
        inn[b].append(a)
    col = [None] * nv

    def ok(v):
        for w in out[v] + inn[v]:
            if col[w] is not None and col[w] == col[v]:
                return False
        for u in [v] + inn[v]:
            cs = {col[w] for w in out[u] if col[w] is not None}
            if len(cs) > 1:
                return False
        return True

    def rec(v):
        if v == nv:
            return True
        for c in range(k):
            col[v] = c
            if ok(v) and rec(v + 1):
                return True
        col[v] = None
        return False
    return rec(0)


def colourable(n, edges, k):
    return any(all(c[a] != c[b] for a, b in edges) for c in product(range(k), repeat=n))


def part_b():
    tested = 0
    for n in range(1, 6):
        allpairs = list(combinations(range(n), 2))
        for mask in range(1 << len(allpairs)):
            edges = [allpairs[t] for t in range(len(allpairs)) if mask >> t & 1]
            if not edges:
                continue
            nv = n
            carcs = []
            for (a, b) in edges:
                r, s = nv, nv + 1
                nv += 2
                carcs += [(r, b), (s, a), (s, r)]
            for k in (3, 4):
                assert colourable(n, edges, k) == fair_backtrack(nv, carcs, k), (n, edges, k)
            tested += 1
    print(f"(b) gadget equivalence holds for all {tested} labelled graphs with >= 1 edge on <= 5 vertices, k = 3, 4")


if __name__ == "__main__":
    part_a()
    part_b()
