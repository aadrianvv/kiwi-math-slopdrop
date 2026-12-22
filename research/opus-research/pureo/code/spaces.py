"""Generators of finite linear spaces (simple rank-3 matroids) given by their lines."""
import itertools, random

def pg2(p):
    pts = []
    for x in range(p):
        for y in range(p):
            pts.append((x, y, 1))
    for x in range(p):
        pts.append((x, 1, 0))
    pts.append((1, 0, 0))
    idx = {v: i for i, v in enumerate(pts)}
    def norm(v):
        v = [c % p for c in v]
        for c in v:
            if c:
                inv = pow(c, p - 2, p)
                return tuple((t * inv) % p for t in v)
    # normalise so that last nonzero coord is 1
    def norm2(v):
        v = [c % p for c in v]
        for c in reversed(v):
            if c:
                inv = pow(c, p - 2, p)
                return tuple((t * inv) % p for t in v)
    idx = {norm2(v): i for i, v in enumerate(pts)}
    lines = set()
    for a, b in itertools.combinations(range(len(pts)), 2):
        u, v = pts[a], pts[b]
        L = frozenset(idx[norm2(tuple(s * u[i] + t * v[i] for i in range(3)))]
                      for s in range(p) for t in range(p) if (s, t) != (0, 0))
        lines.add(L)
    return len(pts), [set(L) for L in lines]

def restrict(n, lines, subset):
    subset = sorted(subset)
    ren = {x: i for i, x in enumerate(subset)}
    out = []
    S = set(subset)
    for L in lines:
        M = L & S
        if len(M) >= 2:
            out.append({ren[x] for x in M})
    return len(subset), out

def is_rank3(n, lines):
    return n >= 3 and all(len(L) < n for L in lines)

def complete(n, lines):
    """add 2-point lines for uncovered pairs"""
    cov = set()
    for L in lines:
        for a, b in itertools.combinations(sorted(L), 2):
            cov.add((a, b))
    out = [set(L) for L in lines]
    for a, b in itertools.combinations(range(n), 2):
        if (a, b) not in cov:
            out.append({a, b})
    return out

def random_space(n, rng, tries=200, maxlen=None):
    """random linear space: greedily add random long lines on uncovered pairs"""
    cov = set()
    lines = []
    for _ in range(tries):
        size = rng.randint(3, maxlen or max(3, n // 2))
        cand = rng.sample(range(n), min(size, n))
        # keep maximal subset with all pairs uncovered (greedy)
        L = []
        for x in cand:
            if all((min(x, y), max(x, y)) not in cov for y in L):
                L.append(x)
        if len(L) >= 3 and len(L) < n:
            for a, b in itertools.combinations(sorted(L), 2):
                cov.add((a, b))
            lines.append(set(L))
    return n, complete(n, lines)

def check_space(n, lines):
    cnt = {}
    for L in lines:
        for a, b in itertools.combinations(sorted(L), 2):
            assert (a, b) not in cnt
            cnt[(a, b)] = 1
    assert len(cnt) == n * (n - 1) // 2
    assert is_rank3(n, lines)
