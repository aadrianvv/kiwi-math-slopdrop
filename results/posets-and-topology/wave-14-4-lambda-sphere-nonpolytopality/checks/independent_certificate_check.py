"""Independent re-verification of LAMBDA-CERTIFICATES.json (verification campaign 2026-12).

Written from the sources, sharing no code with search_lambda_signs.py / replay_lambda_certificates.py.
  1. Rebuilds Delta^d_n and the balls B^{d,i}_n from Novik-Zheng, arXiv:2005.01155, Definition 2.6,
     and Lambda^d_n = lk({1,2}, Delta^{d+2}_{n+2}) (Definition 4.1); cross-checks Delta^4_n (6<=n<=10)
     against Pfeifle's independent explicit facet list (arXiv:2012.11500, proof of Thm. 5.13).
  2. Checks Lambda^d_n (d<=6, n<=d+3): vertex set W_n, centrally symmetric, orientable pseudomanifold,
     cs-ceil(d/2)-neighborly; Lambda^d_{d+1} is a cross-polytope boundary.
  3. Negative control for the facet-sign premise: on 30 random simplicial polytopes (dims 3-5) the sign
     of det[homog(sorted facet), homog(v)] times the fundamental-cycle coefficient is one constant.
  4. Replays both certificates with a weighted union-find; every 3-term relation record is also
     checked to be an exact identity by evaluating it on random real vectors (bookkeeping of
     canonical sorting signs and coefficients); the final record must contradict.
  5. Checks that every facet used as a premise lies in Lambda^d_m with coherent relative orientation
     for m up to n+6 (the general statement is proved in PROOF.md), and the descent link identities
     for 5<=d<=9, d+1<=n<=d+3 (the general statement is Novik-Zheng 2020, Prop. 4.1).
Requires numpy and scipy (review/requirements.txt). Runtime: about 5 seconds.
Role: items 1, 4 re-verify the THEOREM-CRITICAL certificates; items 2, 3, 5 are SANITY-ONLY.
"""
import itertools
import json
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.spatial import ConvexHull

sys.setrecursionlimit(10000)
FS = frozenset


def neg(K):
    return FS(FS(-x for x in f) for f in K)


def join(K, v):
    return FS(f | {v} for f in K)


def boundary(K):
    cnt = {}
    for f in K:
        for x in f:
            r = f - {x}
            cnt[r] = cnt.get(r, 0) + 1
    assert all(c <= 2 for c in cnt.values())
    return FS(r for r, c in cnt.items() if c == 1)


@lru_cache(None)
def Delta(d, n):
    if d == 1:
        cyc = list(range(1, n + 1)) + [-j for j in range(1, n + 1)]
        return FS(FS((cyc[i], cyc[(i + 1) % len(cyc)])) for i in range(len(cyc)))
    if n == d + 1:
        return FS(FS(s * j for s, j in zip(signs, range(1, n + 1)))
                  for signs in itertools.product((1, -1), repeat=n))
    Bm = B(d, n - 1, (d + 1) // 2 - 1)           # B^{d, ceil(d/2)-1}_{n-1}
    old = Delta(d, n - 1)
    assert Bm <= old and neg(Bm) <= old
    return (old - Bm - neg(Bm)) | join(boundary(Bm), n) | join(boundary(neg(Bm)), -n)


@lru_cache(None)
def B(d, n, i):
    if i < 0:
        return FS()
    if d % 2 == 1 and i == (d + 1) // 2:           # B^{2k-1,k}_n := Delta^{2k-1}_n \ B^{2k-1,k-1}_n
        return Delta(d, n) - B(d, n, i - 1)
    if d == 1:
        assert i == 0
        return FS([FS((-1, n))])
    return join(B(d - 1, n - 1, i), n) | join(neg(B(d - 1, n - 1, i - 1)), -n)


def link(K, s):
    s = FS(s)
    return FS(f - s for f in K if s <= f)


def Lam(d, n):
    return link(Delta(d + 2, n + 2), {1, 2})


def perm_sign(t):
    s = 1
    for i in range(len(t)):
        for j in range(i + 1, len(t)):
            if t[i] > t[j]:
                s = -s
    return s


def orient(K):
    """Fundamental-cycle coefficients c(f) on sorted facets; checks boundary(sum c(f) f) = 0."""
    K = [tuple(sorted(f)) for f in K]
    rid = {}
    for f in K:
        for i in range(len(f)):
            rid.setdefault(f[:i] + f[i + 1:], []).append((f, (-1) ** i))
    assert all(len(v) == 2 for v in rid.values())
    nb = {}
    for (f, a), (g, b) in rid.values():
        nb.setdefault(f, []).append((g, a, b))
        nb.setdefault(g, []).append((f, b, a))
    c = {K[0]: 1}
    stack = [K[0]]
    while stack:
        f = stack.pop()
        for g, a, b in nb[f]:
            want = -c[f] * a * b
            if g in c:
                assert c[g] == want
            else:
                c[g] = want
                stack.append(g)
    assert len(c) == len(K)
    tot = {}
    for f in K:
        for i in range(len(f)):
            r = f[:i] + f[i + 1:]
            tot[r] = tot.get(r, 0) + c[f] * (-1) ** i
    assert all(v == 0 for v in tot.values())
    return c


def pfeifle_delta4(n):
    F = set()
    for i in range(1, n - 3):
        F |= {FS({i, i + 1, n - 2, n - 1, n}), FS({-i, -i - 1, n - 2, n - 1, n})}
    F |= {FS({1, -n + 3, n - 2, n - 1, n}), FS({1, -n + 3, -n + 2, n - 1, n}),
          FS({1, -n + 3, -n + 2, -n + 1, n}), FS({1, -n + 3, -n + 2, -n + 1, -n})}
    for l in range(6, n + 1):
        for i in range(1, l - 4):
            F |= {FS({i, i + 1, l - 3, l - 2, l}), FS({i, i + 1, l - 3, l - 1, l}),
                  FS({-i, -i - 1, l - 3, l - 2, l}), FS({-i, -i - 1, l - 3, l - 1, l})}
        F |= {FS(s) for s in [{1, -l + 4, l - 3, l - 2, l}, {1, -l + 4, l - 3, l - 1, l},
                              {1, -l + 4, -l + 3, l - 2, l}, {1, -l + 4, -l + 2, l - 1, l},
                              {1, -l + 4, -l + 2, -l + 1, l}, {1, -l + 4, -l + 3, -l + 1, l},
                              {-l + 4, -l + 3, -l + 2, l - 1, l}, {-l + 4, -l + 3, -l + 2, -l + 1, l}]}
    F |= {FS(s) for s in [{-1, 2, -3, 4, -5}, {1, 2, -3, 4, -5}, {1, 2, 3, 4, -5}, {1, 2, 3, -4, -5},
                          {1, -2, -3, 4, -5}, {1, -2, 3, 4, -5}, {1, -2, 3, -4, -5},
                          {-1, -2, -3, 4, -5}, {-1, -2, 3, 4, -5}, {-1, -2, 3, -4, -5}]}
    F = FS(F)
    return F | neg(F)


class SignedUnionFind:
    def __init__(self):
        self.p, self.s = {}, {}

    def find(self, x):
        if x not in self.p:
            self.p[x], self.s[x] = x, 1
            return x, 1
        sg, y = 1, x
        while self.p[y] != y:
            sg *= self.s[y]
            y = self.p[y]
        return y, sg

    def rel(self, a, b):
        ra, sa = self.find(a)
        rb, sb = self.find(b)
        return sa * sb if ra == rb else 0

    def union(self, a, b, sg):
        ra, sa = self.find(a)
        rb, sb = self.find(b)
        if ra == rb:
            return sa * sb == sg
        self.p[ra], self.s[ra] = rb, sa * sb * sg
        return True


def main():
    rng = np.random.default_rng(1)
    # 1. construction cross-check against an independent source
    for n in range(6, 11):
        assert pfeifle_delta4(n) == Delta(4, n), n
    print("[1] Delta^4_n (6<=n<=10) from Definition 2.6 equals Pfeifle's explicit facet list")
    # 2. properties of Lambda
    for d in range(1, 7):
        for n in range(d + 1, d + 4):
            L = Lam(d, n)
            assert set().union(*L) == set(range(3, n + 3)) | set(-x for x in range(3, n + 3))
            assert neg(L) == L
            orient(L)
            k = (d + 1) // 2
            faces = {FS(s) for f in L for s in itertools.combinations(sorted(f), k)}
            for s in itertools.combinations(range(3, n + 3), k):
                for sg in itertools.product((1, -1), repeat=k):
                    assert FS(a * b for a, b in zip(s, sg)) in faces
    for d in range(1, 8):
        L = Lam(d, d + 1)
        assert len(L) == 2 ** (d + 1) and all(-x not in f for f in L for x in f)
    print("[2] Lambda^d_n: W_n, cs, orientable pseudomanifold, cs-ceil(d/2)-neighborly; n=d+1 cross-polytope")
    # 3. negative control for the facet-sign premise
    for trial in range(30):
        dim = 3 + trial % 3
        P = rng.normal(size=(dim + 3 + trial % 4, dim))
        h = ConvexHull(P)
        labels = rng.permutation(len(P)) + 1
        K = FS(FS(int(labels[i]) for i in s) for s in h.simplices)
        X = {int(labels[i]): np.concatenate([[1.0], P[i]]) for i in range(len(P))}
        verts = set().union(*K)
        c = orient(K)
        vals = {int(np.sign(np.linalg.det(np.array([X[u] for u in f + (v,)])))) * cf
                for f, cf in c.items() for v in verts - set(f)}
        assert len(vals) == 1
    print("[3] facet-sign premise: one global sign on 30 random simplicial polytopes")
    # 4. certificates
    cert = json.loads(Path(__file__).with_name("LAMBDA-CERTIFICATES.json").read_text())
    for C in cert:
        d, n = C["dimension"], C["n"]
        L0, L1 = Lam(d, n), Lam(d, n + 1)
        retained, c, V = L0 & L1, orient(L0), set().union(*L0)
        uf = SignedUnionFind()
        records = C["premises"] + [C["final"]]
        nf = nr = 0
        for idx, r in enumerate(records):
            if r[0] == "facet":
                f, v = tuple(r[1]), r[2]
                assert list(f) == sorted(f) and FS(f) in retained and v in V and v not in f
                t = f + (v,)
                assert uf.union(tuple(sorted(t)), ("TOP",), c[f] * perm_sign(t))
                nf += 1
                continue
            _, terms, k = r
            terms = [(tuple(a), tuple(b), m) for a, b, m in terms]
            assert len(terms) == 3
            labs = set().union(*[set(a) | set(b) for a, b, _ in terms])
            assert labs <= V and all(len(a) == len(b) == d + 2 and list(a) == sorted(a)
                                     and list(b) == sorted(b) for a, b, _ in terms)
            for _ in range(3):
                X = {v: rng.normal(size=d + 2) for v in labs}
                vals = [m * np.linalg.det(np.array([X[u] for u in a])) * np.linalg.det(np.array([X[u] for u in b]))
                        for a, b, m in terms]
                assert abs(sum(vals)) <= 1e-9 * max(1.0, sum(map(abs, vals)))
            others = [uf.rel(a, b) * m for h, (a, b, m) in enumerate(terms) if h != k]
            assert others[0] != 0 and others[0] == others[1]
            a, b, m = terms[k]
            forced = -others[0] * m
            nr += 1
            if idx == len(records) - 1:
                assert uf.rel(a, b) == -forced, "final record is not a contradiction"
            else:
                assert uf.union(a, b, forced), "unexpected early contradiction"
        used = [FS(r[1]) for r in records if r[0] == "facet"]
        for m in range(n + 1, n + 7):
            Lm = Lam(d, m)
            cm = orient(Lm)
            assert all(f in Lm for f in used)
            assert len({c[tuple(sorted(f))] * cm[tuple(sorted(f))] for f in used}) == 1
        print(f"[4] (d,n)=({d},{n}): {nf} facet premises + {nr} relation steps -> contradiction")
        print(f"[5] (d,n)=({d},{n}): premise facets coherently oriented in Lambda^{d}_m for m<={n + 6}")
    for d in range(5, 10):
        for n in range(d + 1, d + 4):
            sh = 2 if d % 2 else 3
            assert link(Lam(d, n), set(range(n + 3 - sh, n + 3))) == Lam(d - sh, n - sh)
    print("[5] descent link identities hold for 5<=d<=9, d+1<=n<=d+3")
    print("ALL INDEPENDENT CHECKS PASSED")


if __name__ == "__main__":
    main()
