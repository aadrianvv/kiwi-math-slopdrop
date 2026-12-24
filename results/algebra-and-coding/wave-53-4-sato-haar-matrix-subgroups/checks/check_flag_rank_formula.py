#!/usr/bin/env python3
"""Wave 53.4 sanity replay (verification campaign, 2026-12).

Part 1: compares the boxed probability with an exact enumeration of all
n x n matrices mod p^e (n = 2), for subgroups K = span(p^{c_j} e_j) (c_j = None:
no constraint, i.e. a Z_p summand of Q) and G = K + span(given vectors).
The image and cokernel type of M are decided mod p^e because every target
exponent is < e.

Part 2: the counterexample Q = C_p + C_{p^2} + C_{p^3}, H_1, H_2, A = C_{p^2},
checked by enumerating Hom(Q, A) and computing images directly (no rank
formula), for p = 2, 3, 5; also the types of H_i and Q/H_i.

Pure Python, exact arithmetic; runtime about 12 s.
"""
import itertools, math
from fractions import Fraction as Fr


def span(gens, mods):
    z = tuple(0 for _ in mods); S = {z}; fr = [z]
    while fr:
        nw = []
        for v in fr:
            for g in gens:
                w = tuple((a + b) % m for a, b, m in zip(v, g, mods))
                if w not in S:
                    S.add(w); nw.append(w)
        fr = nw
    return S


def quotient_type(L, p, e, n):
    """Partition type of (Z/p^e)^n / L, from log_p |p^k X|."""
    q = p ** e; s = []
    allv = list(itertools.product(range(q), repeat=n))
    for k in range(e + 1):
        pk = {tuple((p ** k * x) % q for x in v) for v in allv}
        S = {tuple((a + b) % q for a, b in zip(u, w)) for u in pk for w in L}
        s.append(round(math.log(len(S) // len(L), p)))
    parts = [s[k] - s[k + 1] for k in range(e)]
    return tuple(a for a in (sum(1 for k in range(e) if parts[k] > i) for i in range(n)) if a)


def brute(n, p, e, Kgens, Ggens, A):
    q = p ** e; mods = (q,) * n
    Kbar = span([tuple(x % q for x in g) for g in Kgens], mods)
    Gbar = span([tuple(x % q for x in g) for g in Ggens], mods)
    full = q ** n; cnt = tot = 0; cache = {}
    for entries in itertools.product(range(q), repeat=n * n):
        cols = [tuple(entries[i * n + j] for i in range(n)) for j in range(n)]
        key = frozenset(cols); tot += 1
        if key not in cache:
            L = span(cols, mods); ok = 0
            if len(L) * p ** sum(A) == full and Kbar <= L and len(span(cols + list(Gbar), mods)) == full:
                ok = int(quotient_type(L, p, e, n) == tuple(sorted(A, reverse=True)))
            cache[key] = ok
        cnt += cache[key]
    return Fr(cnt, tot)


def rank_mod_p(vecs, p):
    M = [list(v) for v in vecs]; r = 0
    if not M: return 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], -1, p); M[r] = [(x * inv) % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]; M[i] = [(x - f * y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r


def aut_size(lam, p):
    """|Aut| of the abelian p-group of type lam (Hillar-Rhea)."""
    if not lam: return 1
    e = sorted(lam); k = len(e)
    dd = [max(j for j in range(k) if e[j] == e[i]) + 1 for i in range(k)]
    cc = [min(j for j in range(k) if e[j] == e[i]) + 1 for i in range(k)]
    r = 1
    for i in range(k): r *= p ** dd[i] - p ** i
    for j in range(k): r *= p ** (e[j] * (k - dd[j]))
    for i in range(k): r *= p ** ((e[i] - 1) * (k - cc[i] + 1))
    return r


def formula(n, p, c, Ggens, A):
    A = sorted(A, reverse=True); l = len(A); INF = 10 ** 9
    b = [INF if cj is None else cj for cj in c]
    summ = [j for j in range(n) if b[j] >= 1]
    W = [[g[j] % p for j in summ] for g in Ggens]
    dimW = rank_mod_p(W, p); d = []
    for a in A:
        F = [[1 if jj == j else 0 for jj in summ] for j in summ if b[j] < a]
        d.append(dimW - (dimW + len(F) - rank_mod_p(W + F, p)))
    if any(d[i] < i + 1 for i in range(l)): return Fr(0)
    val = Fr(1, p ** (sum(A) * n)) / aut_size(A, p)
    for k in range(1, n + 1): val *= 1 - Fr(1, p ** k)
    val *= p ** sum(min(a, bj) for a in A for bj in b if bj >= 1)
    for i in range(l): val *= 1 - Fr(p ** i, p ** d[i])
    return val


def part1():
    T = [  # (n, p, e, c, extra generators of G, A)
        (2, 2, 3, [None, None], [(1, 0), (0, 1)], [1]), (2, 2, 3, [None, None], [(1, 0), (0, 1)], [2]),
        (2, 2, 3, [None, None], [(1, 0), (0, 1)], [1, 1]), (2, 2, 3, [None, None], [(1, 0)], [1]),
        (2, 2, 3, [None, None], [(1, 0)], [2]), (2, 2, 3, [None, None], [(1, 0), (0, 2)], [1, 1]),
        (2, 2, 3, [2, None], [(1, 0)], [1]), (2, 2, 3, [2, None], [(1, 0)], [2]),
        (2, 2, 3, [1, None], [(1, 0)], [2]), (2, 2, 3, [1, None], [(1, 1)], [2]),
        (2, 2, 3, [1, None], [(1, 0), (0, 2)], [2]), (2, 2, 3, [1, 2], [(1, 1)], [2]),
        (2, 2, 3, [1, 2], [(1, 1)], [1]), (2, 2, 3, [1, 2], [(1, 2)], [2]),
        (2, 2, 3, [1, 2], [(1, 0), (0, 1)], [2, 1]), (2, 3, 2, [None, None], [(1, 0)], [1]),
        (2, 3, 2, [1, None], [(1, 1)], [1]), (2, 3, 2, [1, None], [(1, 0)], [1, 1]),
        (2, 3, 2, [1, 1], [(1, 1)], [1]),
    ]
    for (n, p, e, c, G, A) in T:
        Kg = [tuple((p ** c[j] if (c[j] is not None and i == j) else 0) for i in range(n)) for j in range(n)]
        Kg = [g for g in Kg if any(g)]
        Gg = [tuple(g) for g in G] + Kg
        bf, fo = brute(n, p, e, Kg, Gg, A), formula(n, p, c, Gg, A)
        assert bf == fo, (n, p, e, c, G, A, bf, fo)
    print("part 1: formula = exact enumeration in", len(T), "cases")


def part2():
    for p in (2, 3, 5):
        mods = (p, p ** 2, p ** 3)
        Q = list(itertools.product(*[range(m) for m in mods]))
        H = [span([(1, 1, p), (0, 0, p * p)], mods), span([(1, 0, p), (0, p, 0)], mods)]
        tors = lambda S, k: sum(1 for v in S if all((p ** k * a) % m == 0 for a, m in zip(v, mods)))
        qt = lambda S, k: sum(1 for v in Q if tuple((p ** k * a) % m for a, m in zip(v, mods)) in S) // len(S)
        for S in H:  # both H_i and Q/H_i of type (2,1): order p^3, p-torsion p^2
            assert len(S) == p ** 3 and tors(S, 1) == p ** 2 and qt(S, 1) == p ** 2 and qt(S, 2) == p ** 3
        res = []
        for Amods in ((p * p,), (p, p)):
            Aels = list(itertools.product(*[range(m) for m in Amods]))
            kil = lambda v, k: all((k * a) % m == 0 for a, m in zip(v, Amods))
            X = [v for v in Aels if kil(v, p)]; Y = [v for v in Aels if kil(v, p * p)]
            size = math.prod(Amods)
            aut = sum(1 for t in itertools.product(Aels, repeat=len(Amods)) if len(span(list(t), Amods)) == size)
            for S in H:
                cnt = sum(1 for a in X for b in Y for cc in Aels
                          if len({tuple((h[0] * a[i] + h[1] * b[i] + h[2] * cc[i]) % Amods[i]
                                        for i in range(len(Amods))) for h in S}) == size)
                res.append(Fr(cnt, aut))
        assert res == [p ** 3, 0, 0, 0], res
        pr = Fr(1, p ** 3) * math.prod(1 - Fr(1, p ** k) for k in (1, 2, 3))
        print(f"part 2, p={p}: kernels with L+H_i=Q, A=C_{{p^2}}: {res[0]} vs {res[1]};"
              f" A=(C_p)^2: {res[2]}, {res[3]}; Haar probabilities {pr} vs 0")


if __name__ == "__main__":
    part1(); part2(); print("all checks passed")
