"""Independent re-implementation of algorithm D' (compressed descending-exit labelling)
and of the chains -> pure order ideal construction, for simple rank-3 matroids N
(finite linear spaces).  Exact integer arithmetic throughout.

Input: n and the multiset of line sizes (all lines, including 2-point lines).
"""
from math import comb
from collections import Counter

def hvec_from_lines(n, sizes):
    """h-vector of M = N^* from the formula
    h_{n-3-j} = C(n-1-j,2) - sum_L C(|L|-1-j,2)."""
    s = n - 3
    return [comb(d + 2, 2) - sum(comb(L - 1 - (s - d), 2) if L - 1 - (s - d) >= 2 else 0 for L in sizes)
            for d in range(s + 1)]

def dprime(n, sizes):
    """Run D'. Returns list of chains (lists of labels) or raises AssertionError."""
    sizes = sorted(sizes, reverse=True)
    K = sizes[0]; k = n - K
    sec = sizes[1:]
    m = [L - 1 for L in sec]
    J = max(m) - 1 if m else 0
    if J <= 0:
        return [], (K, k, J)
    R = [sum(max(mm - i, 0) for mm in m) for i in range(J + 2)]
    # board rows: list of [length, free?]
    rows = [k] * K + list(range(1, k))
    free = list(range(len(rows)))  # row ids
    nu = [None] + [R[i] for i in range(1, J + 1)]
    p = J
    chains = []
    while True:
        if p == 0 or all(nu[i] == 0 for i in range(1, p + 1)):
            break
        free.sort(key=lambda r: -rows[r])
        assert len(free) >= p + 1, "row f_p missing"
        f = [rows[r] for r in free]
        u = [min(k, f[p] + p - i) for i in range(p + 1)]
        q = 0
        while q + 1 <= p and nu[q + 1] >= u[q + 1]:
            q += 1
        chain = []
        removed = set()
        if q > 0:
            for i in range(1, q + 1):
                assert u[i] <= f[i]
                chain.append(u[i]); nu[i] -= u[i]
            for i in range(q + 1):
                removed.add(free[i])
        free = [r for r in free if r not in removed]
        for j in range(q + 1, p + 1):
            if nu[j] > 0:
                v = nu[j]
                need = 2 if j == 1 else 1
                cand = sorted([r for r in free if rows[r] >= v], key=lambda r: rows[r])
                assert len(cand) >= need, "exit row missing"
                for r in cand[:need]:
                    free.remove(r)
                chain.append(v); nu[j] = 0
        if chain:
            chains.append(chain)
        p = q
    assert all(x == 0 for x in nu[1:]), "needs not paid"
    return chains, (K, k, J)

def check_chains(chains, n, sizes):
    sizes = sorted(sizes, reverse=True)
    K = sizes[0]; k = n - K
    m = [L - 1 for L in sizes[1:]]
    J = max(m) - 1 if m else 0
    R = [sum(max(mm - i, 0) for mm in m) for i in range(J + 2)]
    for c in chains:
        assert 1 <= len(c) <= J
        for a, b in zip(c, c[1:]):
            assert a > b or (a == b == k), ("C1", c)
        for t in c:
            assert 1 <= t <= k
    for i in range(1, J + 1):
        assert sum(c[i - 1] for c in chains if len(c) >= i) == R[i], "C2"
    # C3: bipartite matching of label-slots to rows -- check via greedy (Hall for threshold sets)
    slots = []
    for c in chains:
        slots += [c[0], c[0]] + c[1:]
    rowsl = [k] * K + list(range(1, k))
    slots.sort(reverse=True); rowsl.sort(reverse=True)
    assert len(slots) <= len(rowsl)
    for a, b in zip(slots, rowsl):
        assert a <= b, "C3"
    return True

def build_gamma(chains, n, sizes):
    """Theorem 5 construction. Returns set of (a,c,z)."""
    sizes = sorted(sizes, reverse=True)
    K = sizes[0]; k = n - K
    # floor 1 ordering: bricks in chain order, then loose units
    def brick_size(c, s):
        return 1 + sum(1 for t in c if t >= s)
    # composition as list of (kind, id) entries with sizes
    comp = []
    W = n - 1
    for idx, c in enumerate(chains):
        if c[0] >= 1:
            comp.append([idx, brick_size(c, 1)])
    loose = W - sum(x[1] for x in comp)
    assert loose >= 0
    comp += [[None, 1] for _ in range(loose)]
    floors = []
    for s in range(1, k + 1):
        W = n - s
        assert sum(x[1] for x in comp) == W and len(comp) >= 2
        floors.append([x[1] for x in comp])
        if s == k:
            break
        # transition to s+1
        aff = [i for i, x in enumerate(comp) if x[0] is not None and brick_size(chains[x[0]], s + 1) < x[1]]
        for i in aff:
            assert brick_size(chains[comp[i][0]], s + 1) == comp[i][1] - 1
        new = []
        if aff:
            last = aff[-1]
            for i, x in enumerate(comp):
                if i in aff:
                    sz = x[1] - 1
                    ent = [x[0] if sz >= 2 else None, sz]
                    new.append(ent)
                    if i != last:
                        new.append([None, 1])
                else:
                    new.append(x)
        else:
            j = max(i for i, x in enumerate(comp) if x[0] is None)
            new = comp[:j] + comp[j + 1:]
        comp = new
    G = set()
    for s, w in enumerate(floors, start=1):
        W = n - s
        cuts = []
        acc = 0
        for part in w[:-1]:
            acc += part; cuts.append(acc)
        for l in cuts:
            for a in range(W - l):
                for c in range(l):
                    G.add((a, c, s - 1))
    return G, floors

def check_gamma(G, n, sizes):
    s = n - 3
    for (a, b, c) in G:
        for d in ((a - 1, b, c), (a, b - 1, c), (a, b, c - 1)):
            if min(d) >= 0:
                assert d in G, "not down-closed"
        if a + b + c < s:
            assert any(x in G for x in ((a + 1, b, c), (a, b + 1, c), (a, b, c + 1))), "not pure"
        assert a + b + c <= s
    cnt = Counter(a + b + c for (a, b, c) in G)
    h = hvec_from_lines(n, sizes)
    got = [cnt.get(d, 0) for d in range(s + 1)]
    assert got == h, (got, h)
    return True

def full_check(n, sizes):
    chains, _ = dprime(n, sizes)
    check_chains(chains, n, sizes)
    G, floors = build_gamma(chains, n, sizes)
    check_gamma(G, n, sizes)
    return True
