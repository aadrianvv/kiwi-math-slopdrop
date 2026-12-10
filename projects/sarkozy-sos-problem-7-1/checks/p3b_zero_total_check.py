"""SANITY-ONLY independent checks for the zero-total results (verification campaign, P3b).

Covers 01-ordered-total-zero.md and 04-ordered-divisibility.md.  Standard library only.
Run:  python3 p3b_zero_total_check.py   (about 1.5 CPU-minutes)

Part 1  For every zero-total list of length 2..5 with entries in [-6,6]\\{0} that is
        primitive and has no proper zero-sum sublist: compute the types, the allocation
        numbers mu(q,h), M and C_0, and check (a) mu(q_*,1) = M, mu(q_*,h) = 0 for h > 1,
        (b) pure types have no multiplier h > 1, (c) gcd of mu(q,1) over primitive pure
        types equals C_0 (the claimed sharp large-constant divisor).
Part 2  The orbit divisibility of 04: for random finite sets A and every target n with
        p not dividing n, p^{E_p} divides the ordered count R_A(n).
Part 3  Run the controlled-extension schedules of 01 on small forms for the first few
        targets with small constants and verify, by brute-force counting on the final
        finite set, that R_A(n) = c for every 1 <= n <= n_max.  (The proof's constants
        are much larger; here the schedule aborts if an old count exceeds its target.)
"""
import sys
import random
from math import gcd
from functools import reduce
from itertools import product, combinations
from collections import Counter

random.seed(20261210)


def vgcd(v):
    return reduce(gcd, (abs(x) for x in v), 0)


def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


def admissible(ks):
    ell = len(ks)
    if sum(ks) != 0 or 0 in ks or vgcd(ks) != 1:
        return False
    for r in range(1, ell):
        for I in combinations(range(ell), r):
            if sum(ks[i] for i in I) == 0:
                return False
    return True


def types_and_mu(ks):
    """Return {(q, h): mu(q, h)}; q sorted primitive tuple, h > 0, mu = # maps
    slots -> positions of q with fibre sums h*q_j (positions labelled)."""
    ell = len(ks)
    qh = set()
    for P in set_partitions(list(range(ell))):
        if len(P) < 2:
            continue
        vec = [sum(ks[i] for i in g) for g in P]
        assert 0 not in vec
        h = vgcd(vec)
        qh.add((tuple(sorted(x // h for x in vec)), h))
    mu = {}
    for q, h in qh:
        t = len(q)
        cnt = 0
        for sigma in product(range(t), repeat=ell):
            s = [0] * t
            for i, j in enumerate(sigma):
                s[j] += ks[i]
            if all(s[j] == h * q[j] for j in range(t)):
                cnt += 1
        mu[(q, h)] = cnt
    return mu


def vp(n, p):
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def primes_upto(n):
    return [p for p in range(2, n + 1) if all(p % r for r in range(2, int(p ** .5) + 1))]


def C0(ks):
    m = Counter(ks)
    out = 1
    for p in primes_upto(sum(m.values())):
        out *= p ** min(vp(m[k], p) for k in m if k % p)
    return out


def M_of(ks):
    out = 1
    for v in Counter(ks).values():
        for i in range(2, v + 1):
            out *= i
    return out


OK = True


def check(cond, msg):
    global OK
    if not cond:
        print('FAIL ' + msg)
    OK &= bool(cond)


def part1():
    n_lists = 0
    examples = []
    for ell in range(2, 6):
        for ks in product([x for x in range(-6, 7) if x], repeat=ell):
            if list(ks) != sorted(ks) or not admissible(ks):
                continue
            n_lists += 1
            mu = types_and_mu(ks)
            qstar = tuple(sorted(ks))
            M, c0 = M_of(ks), C0(ks)
            check(mu.get((qstar, 1)) == M and all(h == 1 for (q, h) in mu if q == qstar),
                  '%s: mu(q_*,1) = M fails' % (ks,))
            W = sum(abs(x) for x in ks)
            # primitive pure profiles <=> types q with full absolute weight sum|q| = W
            pure = {q: v for (q, h), v in mu.items() if sum(abs(x) for x in q) == W}
            check(all(h == 1 for (q, h) in mu if sum(abs(x) for x in q) == W),
                  '%s: a primitive pure type occurs with a multiplier h > 1' % (ks,))
            g = reduce(gcd, pure.values(), 0)
            check(g == c0, '%s: gcd of pure increments %d != C_0 %d' % (ks, g, c0))
            check(M % c0 == 0, '%s: C_0 does not divide M' % (ks,))
            if c0 != M and len(examples) < 6:
                examples.append((ks, M, c0, sorted(pure.items())))
    print('Part 1: %d admissible zero-total lists (length 2..5, |k| <= 6) checked' % n_lists)
    for ks, M, c0, pure in examples:
        print('   e.g. %s: M=%d, C_0=%d, pure increments %s' % (ks, M, c0, [v for q, v in pure]))


def part2():
    trials = 0
    for ks in [(1, 1, -2), (1, 1, 1, -3), (2, 2, -1, -3), (1, 1, 1, 1, -4), (3, 3, -2, -2, -2),
               (1, 1, 2, 2, -3), (2, 2, 2, -3, -3)]:
        m = Counter(ks)
        for _ in range(30):
            A = random.sample(range(1, 40), 9)
            R = Counter()
            for tup in product(A, repeat=len(ks)):
                R[sum(k * a for k, a in zip(ks, tup))] += 1
            for p in (2, 3, 5):
                E = min(vp(m[k], p) for k in m if k % p)
                for n, cnt in R.items():
                    if n % p:
                        trials += 1
                        check(cnt % p ** E == 0, '%s A=%s n=%d p=%d' % (ks, A, n, p))
    print('Part 2: orbit divisibility p^E_p | R_A(n) (p not dividing n) checked at %d (set, n, p) cases' % trials)


# ---------------- Part 3: the controlled-extension schedule ----------------
class Builder:
    def __init__(self, ks):
        self.ks = list(ks)
        self.ell = len(ks)
        self.W = sum(abs(k) for k in ks)
        self.A = []
        self.L = 1
        self.mu = types_and_mu(ks)
        self.J = max(h for (q, h) in self.mu)

    def count_config(self, q, d):
        """# configurations of type q at primitive target d (distinct values, modulo
        swaps of equal entries of q)."""
        t = len(q)
        Aset = set(self.A)
        cnt = 0
        for head in product(self.A, repeat=t - 1):
            if len(set(head)) < t - 1:
                continue
            rest = d - sum(a * x for a, x in zip(q, head))
            if rest % q[-1] == 0 and rest // q[-1] in Aset and rest // q[-1] not in head:
                cnt += 1
        sym = 1
        for v in Counter(q).values():
            for i in range(2, v + 1):
                sym *= i
        assert cnt % sym == 0
        return cnt // sym

    def extend(self, q, d):
        """Adjoin len(q) fresh values creating one configuration of type q at primitive
        target d; everything else new lands outside [-J*L, J*L]."""
        t = len(q)
        # u0 with q.u0 = d
        coeffs, g = [0] * t, 0
        for i, x in enumerate(q):          # running extended gcd
            if g == 0:
                coeffs[i], g = (1 if x > 0 else -1), abs(x)
                continue
            a, b = g, x
            s0, s1, t0, t1 = 1, 0, 0, 1
            while b:
                qq = a // b
                a, b = b, a - qq * b
                s0, s1 = s1, s0 - qq * s1
                t0, t1 = t1, t0 - qq * t1
            if a < 0:
                a, s0, t0 = -a, -s0, -t0
            coeffs = [c * s0 for c in coeffs]
            coeffs[i] = t0
            g = a
        assert g == 1 and sum(c * x for c, x in zip(coeffs, q)) == 1
        u0 = [c * d for c in coeffs]
        # fresh coefficient vectors that must not be orthogonal to v
        vecs = set()
        for i in range(t):
            for j in range(i + 1, t):
                e = [0] * t
                e[i], e[j] = 1, -1
                vecs.add(tuple(e))
        for r in range(1, self.ell + 1):
            for I in combinations(range(self.ell), r):
                for pat in product(range(-1, t), repeat=r):
                    if all(x == -1 for x in pat):
                        continue
                    c = [0] * t
                    for i, x in zip(I, pat):
                        if x >= 0:
                            c[x] += self.ks[i]
                    vecs.add(tuple(c))
        prop = lambda c: all(c[i] * q[j] == c[j] * q[i] for i in range(t) for j in range(t))
        bad = [c for c in vecs if not prop(c)]
        qq = sum(x * x for x in q)
        while True:
            z = [random.randint(-5, 5) for _ in range(t)]
            dot = sum(a * b for a, b in zip(z, q))
            z = [qq * a - dot * b for a, b in zip(z, q)]          # in ker q
            K = max(abs(x) for x in z) + 1
            v = [K + x for x in z]                                  # all-ones is in ker q
            if all(sum(a * b for a, b in zip(c, v)) != 0 for c in bad):
                break
        mA = max(self.A, default=0)
        N = self.W * (mA + max(abs(x) for x in u0) + 1) + self.J * (self.L + 1) + mA + 1
        u = [a + N * b for a, b in zip(u0, v)]
        assert len(set(u)) == t and min(u) > mA
        assert sum(a * b for a, b in zip(q, u)) == d
        self.A = sorted(self.A + u)

    def raise_cutoff(self, n):
        self.L = max(self.L, n, self.W * max(self.A, default=0))

    def R(self, n_max):
        """Brute-force ordered counts R_A(n), 1 <= n <= n_max, by a meet-in-the-middle split."""
        h = self.ell // 2
        left, right = Counter(), Counter()
        for tup in product(self.A, repeat=h):
            left[sum(k * a for k, a in zip(self.ks[:h], tup))] += 1
        for tup in product(self.A, repeat=self.ell - h):
            right[sum(k * a for k, a in zip(self.ks[h:], tup))] += 1
        return [sum(v * right.get(n - s, 0) for s, v in left.items()) for n in range(1, n_max + 1)]


def schedule(ks, c, n_max, sharp):
    """sharp=False: the M-schedule of the main theorem (non-singleton types brought to T).
    sharp=True : the C_0-schedule (non-pure types rounded up to multiples of C_0, then the
    deficit filled with pure increments)."""
    B = Builder(ks)
    qstar = tuple(sorted(ks))
    types = sorted({q for (q, h) in B.mu})
    M, c0 = M_of(ks), C0(ks)
    pure = {q: B.mu[(q, 1)] for (q, h) in B.mu
            if h == 1 and sum(abs(x) for x in q) == B.W and vgcd(q) == 1}
    T = M
    for n in range(1, n_max + 1):
        B.raise_cutoff(n)
        for q in types:
            if (not sharp and q == qstar) or (sharp and q in pure):
                continue
            old = B.count_config(q, n)
            goal = T if not sharp else -(-old // c0) * c0
            if old > goal:
                return 'abort at n=%d: old count %d > %d' % (n, old, goal)
            for _ in range(goal - old):
                B.extend(q, n)
                B.raise_cutoff(n)
        H = {(q, m): B.count_config(q, m) for q in types for m in range(1, n + 1) if n % m == 0}
        before = sum(B.mu.get((q, n // m), 0) * H[(q, m)] for (q, m) in H)
        deficit = c - before
        if not sharp:
            if deficit < 0 or deficit % M:
                return 'abort at n=%d: deficit %d' % (n, deficit)
            plan = {qstar: deficit // M}
        else:
            # nonnegative combination of pure increments (small DP)
            best = {0: {}}
            for x in range(1, deficit + 1):
                for q, v in pure.items():
                    if x - v in best:
                        best[x] = dict(best[x - v])
                        best[x][q] = best[x].get(q, 0) + 1
                        break
            if deficit < 0 or deficit not in best:
                return 'abort at n=%d: deficit %d not in pure semigroup' % (n, deficit)
            plan = best[deficit]
        for q, k in plan.items():
            for _ in range(k):
                B.extend(q, n)
                B.raise_cutoff(n)
    R = B.R(n_max)
    return R, len(B.A), max(B.A).bit_length()


def part3():
    # c for the M-schedule must be a multiple of M and at least T*sum_{q != q_*, h} mu(q,h) + M
    # (here T = M); the C_0-schedule only needs c to be a multiple of C_0 (and large enough).
    runs = [((1, 1, -2), 8, 12, False), ((1, 1, -2), 10, 12, True), ((-3, 1, 2), 6, 12, False),
            ((1, 1, 1, -3), 33, 6, True), ((1, 1, 1, -3), 6 * 18, 4, False), ((-3, -1, 2, 2), 7, 6, True)]
    for ks, c, n_max, sharp in runs:
        out = schedule(ks, c, n_max, sharp)
        if isinstance(out, str):
            check(False, 'schedule %s c=%d: %s' % (ks, c, out))
            continue
        R, size, bits = out
        check(all(x == c for x in R), 'schedule %s c=%d: R=%s' % (ks, c, R))
        print('Part 3: %s, %s schedule, c=%d: R_A(n) = %d for all 1 <= n <= %d  (|A|=%d, max A has %d bits)'
              % (ks, 'C_0' if sharp else 'M', c, c, n_max, size, bits))


if __name__ == '__main__':
    part1()
    part2()
    part3()
    print('ALL PASS' if OK else 'SOME CHECK FAILED')
    sys.exit(0 if OK else 1)
