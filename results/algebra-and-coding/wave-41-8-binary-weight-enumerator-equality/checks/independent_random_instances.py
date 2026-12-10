"""SANITY-ONLY check for Wave 41.8 (verification campaign 2026-12).  Standard library only.

Independent re-implementation, from the PROOF.md text alone, of the two-code construction
(selector formula H, Walsh clause blocks, base columns h, v, v+h, and the final columns
s and s+h).  For 80 seeded random pairs (F, G) of small CNFs (clause width <= 3 before
gating) it enumerates both codes and checks
  W_0(x) - W_1(x) = (1-x) x^R prod_j x^(2^(k_j-1)-1) (1-x^(2^k_j)) (#SAT(F) - #SAT(G))
coefficientwise, and that W_0 = W_1 and W_0(2) = W_1(2) hold iff #SAT(F) = #SAT(G).
Instances with more than 16 message bits are skipped.  Expected last line:
  independent random instances verified: 75 zero-gap/nonzero-gap: 17 58
"""
import random, itertools
from collections import Counter


def count(cnf, nv):
    return sum(all(any((a[abs(l) - 1] == 1) == (l > 0) for l in C) for C in cnf)
               for a in itertools.product((0, 1), repeat=nv))


def build(F, G, n, m):
    z = n + m
    H = []
    for C in F:
        H.append([(abs(l) - 1, l > 0) for l in C] + [(z, True)])
    for C in G:
        H.append([(abs(l) - 1 + n, l > 0) for l in C] + [(z, False)])
    for i in range(n, n + m):
        H.append([(z, True), (i, False)])
    for i in range(n):
        H.append([(z, False), (i, False)])
    Hn = []
    for C in H:
        C = sorted(set(C))
        vs = [v for v, _ in C]
        if len(set(vs)) < len(vs):
            continue
        Hn.append(C)
    H = Hn
    nu = z + 1
    ny = len(H)
    hb = nu + ny
    nb = hb + 1
    cols = [frozenset([hb])]
    for v in range(hb):
        cols += [frozenset([v]), frozenset([v, hb])]
    for j, C in enumerate(H):
        k = len(C)
        vs = [v for v, _ in C]
        a0 = [0 if pos else 1 for _, pos in C]
        for S in range(1 << k):
            if S == 0:
                c = (1 << k) - 1
            else:
                c = -(-1) ** sum(a0[i] for i in range(k) if S >> i & 1)
            col = {nu + j} | {vs[i] for i in range(k) if S >> i & 1}
            if c < 0:
                col ^= {hb}
            cols += [frozenset(col)] * abs(c)
    s = frozenset([z] + [nu + j for j in range(ny)])
    return cols, s, nb, hb, H


def enum(cols, nb):
    W = Counter()
    for msg in range(1 << nb):
        W[sum(sum(msg >> b & 1 for b in c) % 2 for c in cols)] += 1
    return W


rng = random.Random(7)
tested = 0
gaps = Counter()
for trial in range(80):
    n = rng.randint(1, 3)
    m = rng.randint(1, 3)

    def rc(nv):
        k = rng.randint(1, min(3, nv))
        vs = rng.sample(range(1, nv + 1), k)
        return tuple(v * rng.choice((1, -1)) for v in vs)

    F = [rc(n) for _ in range(rng.randint(1, 2))]
    G = [rc(m) for _ in range(rng.randint(1, 2))]
    cols, s, nb, hb, H = build(F, G, n, m)
    if nb > 16:
        continue
    W0 = enum(cols + [s], nb)
    W1 = enum(cols + [s | {hb}], nb)
    gap = count(F, n) - count(G, m)
    assert (W0 == W1) == (gap == 0), (F, G)
    v0 = sum(c * 2 ** w for w, c in W0.items())
    v1 = sum(c * 2 ** w for w, c in W1.items())
    assert (v0 == v1) == (gap == 0)
    R = 1 + hb
    poly = Counter({R: 1, R + 1: -1})
    for C in H:
        k = len(C)
        e = 2 ** (k - 1) - 1
        new = Counter()
        for d, c in poly.items():
            new[d + e] += c
            new[d + e + 2 ** k] -= c
        poly = new
    keys = set(W0) | set(W1) | set(poly)
    assert all(W0[w] - W1[w] == gap * poly[w] for w in keys), (F, G)
    tested += 1
    gaps[gap == 0] += 1
print("independent random instances verified:", tested, "zero-gap/nonzero-gap:", gaps[True], gaps[False])
