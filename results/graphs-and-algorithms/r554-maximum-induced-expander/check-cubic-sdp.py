"""Finite exact checks for the cubic SDP example; Python 3 standard library only.

The explicit toy graph k=2 checks the bag model, paired roots, all edges and
all routed demands. Its small k is not used in the asymptotic proof. Larger
theorem inputs are checked by symmetry counts on edge orbits, not by claiming
to have materialized a graph of more than 2**528 vertices. All comparisons are
exact rational. The Cauchy charge 3*k*a**(h/2) is rounded UP to 3*k*a**ceil(h/2).
This is a finite check, not the proof for unbounded k.
"""
from fractions import Fraction as F
from itertools import combinations
from collections import defaultdict, Counter


def pair(x, y):
    assert x != y
    return (x, y) if x < y else (y, x)


def gadget_edges():
    # 0 subdivides edge 1--2 of the original K4.
    return [(0, 1), (0, 2)] + [e for e in combinations(range(1, 5), 2)
                                if e != (1, 2)]


def params(k):
    L = 2*k*k
    H = L+k
    s = (1 << k)-1
    a = F(k+1, k)
    return L, H, s, a


def sibling_load(k, j):
    """Exact total same-level demand through a fixed skeleton edge / x."""
    _, H, s, a = params(k)
    return sum((5 if d == H else 1) * a**(d-j)
               * F((1 << k)-(1 << (d-j)), s)
               for d in range(max(j, k), min(H, j+k-1)+1))


def top_charge(k, j):
    """Total rounded Cauchy charge for a skeleton edge / x."""
    L, _, _, a = params(k)
    return 3*k*sum(a**(-(h//2)) for h in range(max(1, j-k+1), min(L, j)+1))


def toy():
    k = 2
    L, H, s, a = params(k)
    # Encode a vertex by side, depth, binary label (as int), gadget position.
    z = {}
    for side in range(2):
        for d in range(H+1):
            for i in range(1 << d):
                for g in range(5 if d == H else 1):
                    z[side, d, i, g] = (a/2)**d
    x = {}
    def add(v, w):
        e = pair(v, w)
        assert e not in x
        x[e] = min(z[v], z[w])
    root_edge = pair((0, 0, 0, 0), (1, 0, 0, 0))
    add(*root_edge)
    for v in z:
        side, d, i, g = v
        if d and g == 0:
            add(v, (side, d-1, i//2, 0))
        if d == H and g == 0:
            for u, w in gadget_edges():
                add((side, d, i, u), (side, d, i, w))
    deg = Counter(v for e in x for v in e)
    assert len(z) == 12 * (1 << H) - 2
    assert set(z) == set(deg) and set(deg.values()) == {3}

    p, y, raw, sibling, top = defaultdict(F), {}, defaultdict(F), defaultdict(F), defaultdict(F)
    def demand(v, w, mass):
        e = pair(v, w)
        assert e not in y and mass > 0
        p[v] += mass
        p[w] += mass
        y[e] = mass

    def pathup(v, ancestor_depth):
        side, d, i, g = v
        result = [v]
        if g in (3, 4):
            result.append((side, d, i, 1))
        if g:
            result.append((side, d, i, 0))
        while d > ancestor_depth:
            i //= 2
            d -= 1
            result.append((side, d, i, 0))
        return result

    for v in z:
        side, d, i, g = v
        if d < k:
            for j in range(i << L, (i+1) << L):
                w = (side, d+L, j, 0)
                mass = z[v]/(1 << L)
                demand(v, w, mass)
                path = pathup(w, d)[::-1]
                assert path[0] == v and len(path) == L+1
                for h, (b, c) in enumerate(zip(path, path[1:]), 1):
                    e = pair(b, c)
                    assert e in x
                    top[e] += mass*3*k*a**((h+1)//2)
        else:
            for j in range(i+1, ((i >> k)+1) << k):
                w = (side, d, j, g)
                mass = z[v]/s
                demand(v, w, mass)
                dlca = d - (i ^ j).bit_length()
                assert dlca >= d-k
                path = pathup(v, dlca) + pathup(w, dlca)[-2::-1]
                assert path[0] == v and path[-1] == w
                assert len(set(path)) == len(path) and len(path)-1 <= 2*k+4
                for b, c in zip(path, path[1:]):
                    e = pair(b, c)
                    assert e in x
                    raw[e] += mass
                    sibling[e] += mass*(len(path)-1)
    for (v, w), mass in y.items():
        assert s*mass <= min(p[v], p[w])
    for (v, w), weight in x.items():
        assert min(p[v], p[w]) >= weight
    assert p[root_edge[0]] == p[root_edge[1]] == x[root_edge] == 1
    assert raw[root_edge] == top[root_edge] == 0
    known = {j: (sibling_load(k, j), top_charge(k, j)) for j in range(1, H+1)}
    for e, weight in x.items():
        v, w = e
        if v[1] != w[1]:
            j = max(v[1], w[1])
            assert (raw[e]/weight, top[e]/weight) == known[j]
        elif e != root_edge:
            assert v[1] == w[1] == H and raw[e] <= 5*weight and top[e] == 0
        assert sibling[e] + top[e] <= 54*k*k*weight
    print("toy k=2: vertices", len(z), "edges", len(x), "demand pairs", len(y),
          "all row, routing and orbit checks pass")


def compressed(k):
    assert k >= 16
    L, H, s, a = params(k)
    n = 12*(1 << H)-2
    edges = 1 + 2*((1 << (H+1))-2 + 7*(1 << H))
    assert 2*edges == 3*n
    assert ((1 << k)-1) == s and a**k >= 2 and a**k < 3
    assert a**L >= s and (1 << L) >= s
    # All possible same-level charge types: truncate at root or leaf, or
    # use all k ordinary levels. The middle interval k..H-k is homogeneous.
    types = list(range(1, k+1)) + list(range(H-k+1, H+1))
    local = max([F(5)] + [sibling_load(k, j) for j in types])
    assert local <= 15*k
    assert (2*k+4)*local <= 45*k*k
    # The maximum top charge is attained for steps 1..k (j=k).
    # Every other edge has a contiguous window of at most k steps and
    # a**(-floor(h/2)) is nonincreasing. The rounded inverse weights
    # sum to at most 1 + 2*sum_{j>=1} a**(-j) = 1+2k <= 3k.
    high = top_charge(k, k)
    assert 1+2*k <= 3*k and high <= 9*k*k
    assert 2*((2*k+4)*local + high) <= 108*k*k
    # Tent upper bound, ball cardinality, size and centroid thresholds.
    r = k//4
    b = [min(j, r-j) for j in range(r+1)]
    B = sum(v*v for v in b)
    diff = sum((v-w)**2 for v, w in zip(b, b[1:]))
    assert b[0] == b[-1] == 0 and diff <= r
    assert 64*B >= r**3 and 5*r >= k
    assert 30*(1 << (2*r)) <= s and 3*r*k*k <= 4800*B
    relaxed = (3*s+7)//8
    assert relaxed >= 10 and 12*s <= 32*relaxed
    assert 3*(1 << k) <= 6*s
    print("compressed k=%d: H=%d, n has %d bits, all checks pass" %
          (k, H, n.bit_length()))


if __name__ == "__main__":
    toy()
    for k in (16, 17, 20, 31, 32, 48, 64, 80, 96, 128):
        compressed(k)
