#!/usr/bin/env python3
"""SANITY-ONLY checks for P3c (signed lists of lengths two to four).

Verification campaign 2026-12. Standard library only. Deterministic.

Part 1  Exceptional-ratio enumerations of mixed-sign-arity-four.md:
        (a) for (a,a,2a,-b) (a odd, b even, gcd 1) the imprimitive mod-2 terminal
            profile (4a,-b) has an essential proper fresh vector proportional to it
            exactly for (a,b) in {(1,2),(3,4),(3,8)};
        (b) for (a,a,a,-3B) the profile (3a,-3B) is unsafe exactly for (a,B)=(2,1);
        (c) for one repeated pair (k,k,p,q), k odd, p,q even, neither equal to 2k,
            the profile (2k,p,q) never has a proper proportional fresh vector.
        The search is a brute force over all ways to put a subset of the slots on
        the fresh values of the profile (all assignments of slots to labels/old).
Part 2  Zero-gradient ("fixed") outputs of the explicit repair blocks, computed
        exactly from affine forms in independent parameters, compared with the
        tables in mixed-sign-quadruple.md and mixed-sign-one-positive-quartics.md.
Part 3  Small exact-constant schedules for signed pairs/triples
        (signed-pairs-and-triples.md): greedy runs of the (2,-1) and (1,1,-3)
        unit increments with brute-force recount.
"""
import itertools
import random
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd

FAIL = []


def check(cond, msg):
    if not cond:
        FAIL.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------- Part 1
def unsafe_proper(coeffs, profile_groups):
    """coeffs: list of slot coefficients.  profile_groups: list of lists of slot
    indices (a same-sign grouping using all slots); s = group sums.
    Return True if some assignment of a PROPER nonempty subset of slots to the
    labels (others old) gives a fresh vector v = lambda*s, lambda != 0, with every
    used label's net coefficient nonzero (essential), or a full assignment with
    lambda != 1."""
    s = [sum(coeffs[i] for i in g) for g in profile_groups]
    t = len(s)
    r = len(coeffs)
    for assign in itertools.product(range(t + 1), repeat=r):  # t == old
        v = [0] * t
        used = [False] * t
        for i, lab in enumerate(assign):
            if lab < t:
                v[lab] += coeffs[i]
                used[lab] = True
        if not any(used):
            continue
        if any(used[j] and v[j] == 0 for j in range(t)):
            continue  # not essential
        # proportional?
        lam = None
        ok = True
        for j in range(t):
            f = Fraction(v[j], s[j])
            if lam is None:
                lam = f
            elif f != lam:
                ok = False
                break
        if not ok or lam == 0:
            continue
        full = all(lab < t for lab in assign)
        if not full or lam != 1:
            return True
    return False


def part1():
    bad = []
    for a in range(1, 26, 2):
        for b in range(2, 41, 2):
            if gcd(a, b) != 1:
                continue
            coeffs = [a, a, 2 * a, -b]
            if sum(coeffs) == 0:
                continue  # total-zero lists are treated by 01-ordered-total-zero.md
            if unsafe_proper(coeffs, [[0, 1, 2], [3]]):
                bad.append((a, b))
    print("Part 1a: unsafe (a,b) for (a,a,2a,-b), nonzero total, a<=25 odd, b<=40 even:", bad)
    check(bad == [(1, 2), (3, 4), (3, 8)], "1a exceptional list")
    bad = []
    for a in range(1, 31):
        for B in range(1, 31):
            if a % 3 == 0 or gcd(a, B) != 1:
                continue
            coeffs = [a, a, a, -3 * B]
            if sum(coeffs) == 0:
                continue  # total-zero lists are treated by 01-ordered-total-zero.md
            if unsafe_proper(coeffs, [[0, 1, 2], [3]]):
                bad.append((a, B))
    print("Part 1b: unsafe (a,B) for (a,a,a,-3B), nonzero total, a,B<=30:", bad)
    check(bad == [(2, 1)], "1b exceptional list")
    n = 0
    for k in range(-9, 10, 2):
        for p in range(-14, 15, 2):
            for q in range(p + 2, 15, 2):
                if 0 in (p, q) or 2 * k in (p, q) or k == 0:
                    continue
                c = [k, k, p, q]
                if not (min(c) < 0 < max(c)) or sum(c) == 0:
                    continue
                if gcd(gcd(abs(k), abs(p)), abs(q)) != 1:
                    continue
                n += 1
                check(not unsafe_proper(c, [[0, 1], [2], [3]]), f"1c {c}")
    print(f"Part 1c: {n} lists (k,k,p,q) with k odd, p,q even, not 2k: profile (2k,p,q) safe")


# ---------------------------------------------------------------- Part 2
class Aff:
    __slots__ = ("c", "g")

    def __init__(self, c, g):
        self.c = c
        self.g = tuple(g)


def fixed_outputs(coeffs, old, new, positive_only=True, essential=True):
    """All tuples (slot -> value) using at least one new value with zero gradient.
    Returns Counter output -> ordered count."""
    vals = [("o", Aff(a, (0,) * len(new[0][1].g)), a) for a in old] + [("n", v, name) for name, v in new]
    dim = len(new[0][1].g)
    cnt = Counter()
    r = len(coeffs)
    for tup in itertools.product(range(len(vals)), repeat=r):
        if all(vals[i][0] == "o" for i in tup):
            continue
        g = [0] * dim
        c = 0
        for k, i in zip(coeffs, tup):
            v = vals[i][1]
            c += k * v.c
            gg = v.g
            for j in range(dim):
                if gg[j]:
                    g[j] += k * gg[j]
        if any(g):
            continue
        if essential:
            net = defaultdict(int)
            for k, i in zip(coeffs, tup):
                net[i] += k
            if any(x == 0 for x in net.values()):
                continue
        if positive_only and c <= 0:
            continue
        cnt[c] += 1
    return cnt


def quadruple_block(q, t, old):
    params = ["U"] + [f"V{b}" for b in old] + [f"W{b}" for b in old]
    idx = {p: i for i, p in enumerate(params)}
    dim = len(params)

    def e(*pairs, c=0):
        g = [0] * dim
        for coef, p in pairs:
            g[idx[p]] += coef
        return Aff(c, g)

    new = [("U", e((1, "U"))), ("X", e((q, "U"), c=t))]
    for b in old:
        new += [(f"V{b}", e((1, f"V{b}"))), (f"W{b}", e((1, f"W{b}"))),
                (f"Z{b}", e((q, "U"), (q, f"V{b}"), c=t - q * b)),
                (f"Y{b}", e((q, f"V{b}"), (q, f"W{b}"), c=t - q * b)),
                (f"T{b}", e((2 * q, f"W{b}"), c=t - q * b))]
    return new


def part2():
    old = [1, 3, 4]
    for q in (2, 3, 4):
        t = 7 * q + 5
        new = quadruple_block(q, t, old)
        got = fixed_outputs([1, 1, -q, -q], old, new)
        exp = Counter()
        exp[2 * t] += 1
        for a in old:
            for b in old:
                if t + a - q * b > 0:
                    exp[t + a - q * b] += 14
        check(got == exp, f"quadruple q={q} full fixed outputs")
        g3 = fixed_outputs([1, 1, -q], old, new, positive_only=False)
        e3 = Counter({t + a: 2 for a in old})
        check(g3 == e3, f"quadruple q={q} x+x'-qy fixed outputs {sorted(g3.items())}")
        g4 = fixed_outputs([1, -q, -q], old, new, positive_only=False)
        e4 = Counter({t - q * b: 7 for b in old})
        check(g4 == e4, f"quadruple q={q} x-qy-qy' fixed outputs")
        g2 = fixed_outputs([1, -q], old, new, positive_only=False)
        check(g2 == Counter({t: 1}), f"quadruple q={q} binary fixed outputs")
        # growing G-values used in fixed full tuples have exactly two witnesses
        forms = Counter()
        vals = [(Aff(a, (0,) * len(new[0][1].g))) for a in old] + [v for _, v in new]
        for x in vals:
            for y in vals:
                gg = tuple(xi - q * yi for xi, yi in zip(x.g, y.g))
                if any(gg):
                    forms[(x.c - q * y.c, gg)] += 1
        U = new[0][1]
        for b in old:
            for key in [(t - q * b, tuple(q * gi for gi in U.g))]:
                check(forms[key] == 2, f"quadruple q={q} pairing at qU+t-qb")
        print(f"Part 2: (1,1,-{q},-{q}) repair block: fixed outputs match the table "
              f"({sum(got.values())} full tuples); 3-slot lists 2 and 7; binary only t")

    # forward 3w-2(x1+x2+x3)
    old = [1, 2, 4]
    d = 11
    sa = {a: d - 2 * a for a in old if d - 2 * a > 0}
    params = ["U"] + [f"V{a}_{i}" for a in sa for i in range(1, 5)]
    idx = {p: i for i, p in enumerate(params)}
    dim = len(params)

    def e(*pairs, c=0):
        g = [0] * dim
        for coef, p in pairs:
            g[idx[p]] += coef
        return Aff(c, g)

    new = [("U", e((1, "U"))), ("W", e((2, "U"), c=d))]
    for a, s in sa.items():
        V = {i: f"V{a}_{i}" for i in range(1, 5)}
        for i in range(1, 5):
            new.append((V[i], e((1, V[i]))))
        edges = [(1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]
        for i, j in edges:
            new.append((f"H{a}_{i}{j}", e((2, V[i]), (2, V[j]), c=s)))
        for i in (1, 2):
            new.append((f"H{a}_U{i}", e((2, "U"), (2, V[i]), c=s)))
    got = fixed_outputs([3, -2, -2, -2], old, new)
    exp = Counter({3 * d: 1})
    for s in sa.values():
        exp[s] += 48
    check(got == exp, f"forward cubic gadget {sorted(got.items())}")
    # new bases s_a + 2v have exactly three sources
    vals = [Aff(a, (0,) * dim) for a in old] + [v for _, v in new]
    forms = Counter()
    for w in vals:
        for u in vals:
            gg = tuple(wi - 2 * ui for wi, ui in zip(w.g, u.g))
            forms[(w.c - 2 * u.c, gg)] += 1
    for a, s in sa.items():
        for p in ["U"] + [f"V{a}_{i}" for i in range(1, 5)]:
            key = (s, tuple(2 if k == idx[p] else 0 for k in range(dim)))
            check(forms[key] == 3, f"cubic base s_a+2v sources {a},{p}: {forms[key]}")
    print("Part 2: forward 3w-2(x1+x2+x3) gadget: fixed outputs 3d (1) and s_a (48); "
          "each base s_a+2v has exactly 3 sources")

    # one-parameter two-value repairs
    def two_value(coeffs, U, W, old):
        new = [("U", Aff(U[0], (U[1],))), ("W", Aff(W[0], (W[1],)))]
        return fixed_outputs(coeffs, old, new)

    old = [1, 2, 5]
    d = 40
    got = two_value([2, 2, 2, -3], (0, 1), (-d, 2), old)  # W = 2U - d
    exp = Counter({3 * d: 1})
    for a in old:
        exp[d + 2 * a] += 6
    check(got == exp, f"reverse cubic {got}")
    got = two_value([4, -3, -3, -6], (0, 1), (d, 3), old)  # W = 3U + d
    exp = Counter({4 * d: 1})
    for a in old:
        if d - 6 * a > 0:
            exp[d - 6 * a] += 2
    check(got == exp, f"(4,-3,-3,-6) {got}")
    got = two_value([3, 3, 6, -4], (0, 1), (-d, 3), old)  # W = 3U - d
    exp = Counter({4 * d: 1})
    for a in old:
        exp[d + 6 * a] += 2
    check(got == exp, f"(3,3,6,-4) {got}")
    # 3U - 2W = d, direction (2,3): U = 2P + u0, W = 3P + w0
    u0 = 0 if d % 2 == 0 else 1
    w0 = (3 * u0 - d) // 2
    assert 3 * u0 - 2 * w0 == d
    got = two_value([3, 3, 6, -8], (u0, 2), (w0, 3), old)
    exp = Counter({4 * d: 1})
    for a in old:
        exp[d + 3 * a] += 2
    check(got == exp, f"(3,3,6,-8) {got}")
    print("Part 2: two-value repairs (2,2,2,-3), (4,-3,-3,-6), (3,3,6,-4), (3,3,6,-8): "
          "fixed outputs as stated")


# ---------------------------------------------------------------- Part 3
def count_form(coeffs, A, n):
    return sum(1 for t in itertools.product(A, repeat=len(coeffs))
               if sum(k * x for k, x in zip(coeffs, t)) == n)


def counts_all(coeffs, A):
    c = Counter()
    for t in itertools.product(A, repeat=len(coeffs)):
        c[sum(k * x for k, x in zip(coeffs, t))] += 1
    return c


def greedy_unit(coeffs, direction, intended, c, nmax, seed):
    """Repeatedly add a two-element block (u,v) on intended(u,v)=n along direction,
    choosing the step so that no positive output <= current max is changed except n,
    and so that no new count exceeds c.  Brute-force recount every time."""
    rng = random.Random(seed)
    A = {1}
    for n in range(1, nmax + 1):
        while True:
            cur = counts_all(coeffs, sorted(A))
            if cur[n] >= c:
                check(cur[n] == c, f"overshoot at {n}")
                break
            # find u0,v0 with intended = n, then move far along direction
            base = intended(n)
            step = 1 + max(A) + rng.randrange(1, 50)
            for extra in range(0, 10000):
                T = step * 40 + extra
                u = base[0] + direction[0] * T
                v = base[1] + direction[1] * T
                if u in A or v in A or u == v or u <= 0 or v <= 0:
                    continue
                B = sorted(A | {u, v})
                new = counts_all(coeffs, B)
                ok = new[n] == cur[n] + 1
                for m in range(1, max(n, 1) + 1):
                    if m != n and new[m] != cur[m]:
                        ok = False
                for m, val in new.items():
                    if m > 0 and val > c:
                        ok = False
                    if m > n and cur[m] > 0 and new[m] != cur[m]:
                        ok = False
                if ok:
                    A = set(B)
                    break
            else:
                check(False, f"no block found {coeffs} n={n}")
                return A
    final = counts_all(coeffs, sorted(A))
    check(all(final[m] == c for m in range(1, nmax + 1)), f"{coeffs} final counts")
    return A


def part3():
    # (2,-1), c = 1: 2u - v = n, direction (1,2)
    A = greedy_unit([2, -1], (1, 2), lambda n: (0, -n), 1, 12, 1)
    print(f"Part 3: (2,-1), c=1: R_A(n)=1 for 1<=n<=12 with |A|={len(A)}")
    # (1,1,-3), c = 2: 2u - 3v = n, direction (3,2); base u = 2n, v = n
    A = greedy_unit([1, 1, -3], (3, 2), lambda n: (2 * n, n), 2, 8, 2)
    print(f"Part 3: (1,1,-3), c=2: R_A(n)=2 for 1<=n<=8 with |A|={len(A)}")


if __name__ == "__main__":
    part1()
    part2()
    part3()
    print("ALL PASS" if not FAIL else f"{len(FAIL)} FAILURES")
    raise SystemExit(1 if FAIL else 0)
