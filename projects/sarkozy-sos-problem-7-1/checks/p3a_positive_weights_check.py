"""SANITY-ONLY independent checks for the positive-weight results (verification campaign, P3a).

Covers weighted-representations-all-lengths.md and weighted-representations-constants.md.
Written independently of verify_125.py: it does not use the root rho of x^3-x^2+1.
Standard library only.  Run:  python3 p3a_positive_weights_check.py
"""
import sys


# ---------- exact truncated series ----------
def digit_set(b, allowed, N):
    """Indicator list on [0,N) of {sum_j d_j b^j : d_j in allowed(j), finitely many nonzero}."""
    vals = {0}
    j = 0
    while b ** j < N:
        vals = {v + d * b ** j for v in vals for d in allowed(j) if v + d * b ** j < N}
        j += 1
    ind = [0] * N
    for v in vals:
        ind[v] = 1
    return ind


def rep_counts(A, weights, N):
    """r(n) = #{(a_1..a_d) in A^d : sum k_i a_i = n} for 0 <= n < N (ordered tuples, exact).
    Exact on [0,N) because every weight is >= 1 and A is given on [0,N)."""
    r = [0] * N
    r[0] = 1
    for k in weights:
        nz = [a * k for a in range(N) if A[a] and a * k < N]
        new = [0] * N
        for i, v in enumerate(r):
            if v:
                for j in nz:
                    if i + j >= N:
                        break
                    new[i + j] += v
        r = new
    return r


def eventual(r, tail=0.5):
    """(c, onset) if r is constant on its last half, onset = least n0 with r(n)=c on [n0,N)."""
    c = r[-1]
    if any(x != c for x in r[int(len(r) * tail):]):
        return None
    n0 = len(r) - 1
    while n0 > 0 and r[n0 - 1] == c:
        n0 -= 1
    return c, n0


# ---------- tilings of cyclic groups by backtracking ----------
def tiles_cyclic(B, Nmax=40):
    """Least N <= Nmax with a complement C, B (+) C = Z/N exactly; None if there is none."""
    for N in range(len(B), Nmax + 1):
        if N % len(B) or len({x % N for x in B}) < len(B):
            continue
        cov = [0] * N

        def bt(start):
            while start < N and cov[start]:
                start += 1
            if start == N:
                return []
            for x in B:
                t = (start - x) % N
                cells = [(t + y) % N for y in B]
                if all(cov[c] == 0 for c in cells):
                    for c in cells:
                        cov[c] = 1
                    rest = bt(start)
                    if rest is not None:
                        return [t] + rest
                    for c in cells:
                        cov[c] = 0
            return None

        res = bt(0)
        if res is not None:
            return N, sorted(res)
    return None


# ---------- exhaustive enumeration of finite-excess covers ----------
def covers(B, cost, budget, maxexcess, horizon):
    """All Boolean T subset N_0 with m_j = #{(e,t): e+t=j} >= 1 for all j, whose excess
    positions (m_j > 1) all lie below `horizon`, with total excess <= maxexcess and
    sum_j cost(j)(m_j-1) <= budget.  Past `horizon` the cover must be exact, which forces
    t_j = 1 - sum_{e in B, e>0} t_{j-e}; we follow this deterministic recurrence until its
    state (last max B bits) repeats, rejecting if a value leaves {0,1}.
    Returns a list of (excess, cost, prefix of T)."""
    B = sorted(B)
    mB = B[-1]
    out = []

    def mult(T, j):
        return sum(1 for e in B if j - e >= 0 and T[j - e])

    def rec(T, j, exc, cst):
        if j == horizon:
            T2 = list(T)
            seen = set()
            while True:
                jj = len(T2)
                v = 1 - sum(1 for e in B if e > 0 and jj - e >= 0 and T2[jj - e])
                if v not in (0, 1):
                    return
                T2.append(v)
                key = tuple(T2[-mB:])
                if key in seen:
                    out.append((exc, cst, tuple(T)))
                    return
                seen.add(key)
        for t in (0, 1):
            T.append(t)
            m = mult(T, j)
            if m >= 1:
                e2, c2 = exc + m - 1, cst + cost(j) * (m - 1)
                if e2 <= maxexcess and c2 <= budget:
                    rec(T, j + 1, e2, c2)
            T.pop()

    rec([], 0, 0, 0)
    return out


def least_excess_by_residue(B, horizon=14):
    d = len(B)
    best = {}
    for e, _, _ in covers(B, lambda j: 0, 0, 3 * d, horizon):
        best[e % d] = min(best.get(e % d, 10 ** 9), e)
    return best


def window_search(weights, c, n0, N):
    """Depth-first search over A cap [1,N] (with 0 in A), deciding membership of n in increasing
    order; r(n) only depends on A cap [0,n] since all weights are >= 1.  Returns True iff some A
    has r(n) = c for all n0 <= n <= N."""
    sys.setrecursionlimit(10000)
    weights = sorted(weights)

    def r_at(n, A):
        ways = {0: 1}
        for k in weights:
            new = {}
            for s, w in ways.items():
                for a in A:
                    t = s + k * a
                    if t > n:
                        break
                    new[t] = new.get(t, 0) + w
            ways = new
        return ways.get(n, 0)

    def rec(n, A):
        if n > N:
            return True
        for x in (1, 0):
            if x:
                A.append(n)
            good = n < n0 or r_at(n, A) == c
            if good and rec(n + 1, A):
                return True
            if x:
                A.pop()
        return False

    if n0 == 0 and c != 1:          # r(0) = 1 when 0 is in A
        return False
    return rec(1, [0])


OK = True


def check(cond, msg):
    global OK
    print(('PASS ' if cond else 'FAIL ') + msg)
    OK &= bool(cond)


def main():
    # 1. Tiling claims for exponent sets.
    check(tiles_cyclic([0, 1, 5])[0] == 3, '{0,1,5} (weights 1,2,32) tiles Z/3')
    check(tiles_cyclic([0, 1, 4, 5])[0] == 8, '{0,1,4,5} (weights 1,2,16,32) tiles Z/8')
    check(tiles_cyclic([0, 1, 3]) is None, '{0,1,3} (weights 1,2,8) tiles no Z/N with N <= 40')
    check(tiles_cyclic([0, 2, 3]) is None, '{0,2,3} (weights 1,4,8) tiles no Z/N with N <= 40')

    # 2. Least finite excess in each residue class mod d (constants file, Section 4).
    be = least_excess_by_residue([0, 1, 5])
    check(be == {2: 2, 0: 3, 1: 4}, 'E({0,1,5}): least excess per residue %s (claimed 2,3,4)' % be)
    for B in ([0, 1], [0, 2], [0, 1, 2], [0, 2, 4], [0, 1, 4, 5]):
        print('     least excess per residue mod %d for B=%s: %s' % (len(B), B, least_excess_by_residue(B)))

    # 3. (1,2,32): least dyadically weighted excess sum_j 2^j (m_j - 1), exhaustive.
    #    Positions j >= 9 cost >= 512 > 300, so horizon 10 is complete for budget 300.
    res = covers([0, 1, 5], lambda j: 2 ** j, 300, 4, 10)
    for e, claimed in ((2, 66), (3, 296), (4, 166)):
        cs = sorted(c for ex, c, _ in res if ex == e)
        check(cs and cs[0] == claimed and cs.count(cs[0]) == 1,
              '(1,2,32) excess %d: least weighted excess %s, unique=%s (claimed %d)'
              % (e, cs[0] if cs else None, bool(cs) and cs.count(cs[0]) == 1, claimed))

    # 4. (1,2,32) witnesses: positive sets (translate by 1) with the claimed count and onset.
    N = 1400
    for c, onset, r3, extra in ((4, 101, 0, {1}), (8, 331, 2, {0, 3}), (16, 201, 1, {0, 2})):
        A0 = digit_set(2, lambda j: range(2) if (j % 3 == r3 or j in extra) else (0,), N)
        A = [0] + A0[:-1]
        ev = eventual(rep_counts(A, [1, 2, 32], N))
        check(ev == (c, onset), '(1,2,32) witness T=(%d+3N_0) u %s: (count,onset)=%s, claimed (%d,%d)'
              % (r3, sorted(extra), ev, c, onset))

    # 5. The (1,2) example of the constants file.
    N = 3000
    hi = {0}
    for j in range(1, 7):
        hi |= {v + 4 ** j for v in hi}
    A = [0] * N
    for v in hi:
        for dgt in (0, 3):
            if v + dgt < N:
                A[v + dgt] = 1
    r = rep_counts(A, [1, 2], N)
    check(r[1] == 0 and r[5] == 0 and all(x == 1 for x in r[6:N // 2]),
          '(1,2) example: r(1)=r(5)=0 and r(n)=1 for 6 <= n < %d' % (N // 2))

    # 6. Sufficiency constructions: digit sets, disjoint translates (x m^d), dilation (x q^(d-1)),
    #    mixed radix at a composite base.
    def build(b, B, allowed, shifts=(0,), q=1, N=3000):
        A0 = digit_set(b, allowed, N)
        A1 = [0] * N
        for s in shifts:
            for a in range(N - s):
                if A0[a]:
                    assert not A1[a + s], 'translates overlap'
                    A1[a + s] = 1
        A2 = [0] * N
        for a in range(N):
            if A1[a]:
                for t in range(q):
                    if q * a + t < N:
                        A2[q * a + t] = 1
        return eventual(rep_counts(A2, [b ** e for e in B], N))

    every3 = lambda j: range(2) if j % 3 == 0 else (0,)
    cases = [
        ('(1,3), b=3, T=2N_0: exact', build(3, [0, 1], lambda j: range(3) if j % 2 == 0 else (0,)), 1),
        ('(1,2,4), T=3N_0: exact', build(2, [0, 1, 2], every3), 1),
        ('(1,2,16,32), T={0,2}+8N_0: exact', build(2, [0, 1, 4, 5], lambda j: range(2) if j % 8 in (0, 2) else (0,)), 1),
        ('(1,2,4), two disjoint translates: 2^3', build(2, [0, 1, 2], every3, shifts=(0, 2)), 8),
        ('(1,2,4), dilation q=3: 3^2', build(2, [0, 1, 2], every3, q=3, N=6000), 9),
        ('(1,2,4), T=3N_0 u {1}: excess 3 -> 2^3', build(2, [0, 1, 2], lambda j: range(2) if j % 3 == 0 or j == 1 else (0,)), 8),
        # base 6 = 2*3, slot 1 (factor 2) digits a in {0,1}, slot 2 (factor 3) digits 2a', a' in {0,1,2}
        # T_1 = 2N_0 (excess 0), T_2 = 2N_0 u {1} (excess 2): constant 2^0 * 3^2
        ('(1,6), mixed radix 6=2*3, slot covers 2N_0 and 2N_0 u {1}: 3^2',
         build(6, [0, 1], lambda j: [a + 2 * a2 for a in (range(2) if j % 2 == 0 else (0,))
                                     for a2 in (range(3) if (j % 2 == 0 or j == 1) else (0,))]), 9),
    ]
    for name, ev, expect in cases:
        print('     %s -> (count, normalized onset) = %s' % (name, ev))
        if expect is not None:
            check(ev is not None and ev[0] == expect, name)

    # 7. Exhaustive window search (finite, rigorous for the stated window only): is there any
    #    A subset N_0 with 0 in A and r(n) = c for every n0 <= n <= N?  'none' is consistent with
    #    the classification / constant criterion; 'exists' for every admissible pair tested.
    for w, c, n0, N, expect in [
            ((1, 1, 2), 1, 12, 60, False), ((1, 1, 2), 2, 12, 60, False), ((1, 1, 2), 4, 12, 60, False),
            ((1, 2, 3), 1, 12, 60, False), ((1, 2, 3), 2, 12, 60, False),
            ((1, 2, 6), 1, 12, 60, False), ((1, 2, 6), 2, 12, 60, False),
            ((1, 2, 8), 2, 12, 300, False), ((1, 4, 8), 2, 12, 300, False),
            ((1, 2, 4), 3, 12, 60, False), ((1, 3, 9), 2, 12, 150, False),
            ((1, 2, 32), 1, 12, 150, False), ((1, 2, 32), 2, 4, 300, False), ((1, 2, 32), 4, 12, 150, False),
            ((1, 2, 4), 1, 0, 150, True), ((1, 2, 4), 2, 4, 150, True), ((1, 2, 4), 4, 8, 150, True),
            ((1, 3, 9), 4, 12, 150, True)]:
        found = window_search(w, c, n0, N)
        check(found == expect, 'window search %s c=%d on [%d,%d]: %s' % (w, c, n0, N, 'exists' if found else 'none'))

    print('ALL PASS' if OK else 'SOME CHECK FAILED')
    return 0 if OK else 1


if __name__ == '__main__':
    sys.exit(main())
