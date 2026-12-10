"""SANITY-ONLY check for Audit A3 (verification campaign 2026-12).

Independent of verify-monic-sharp-onset.py.  Standard library only.
(a) Brute force: M_d(k) = max over monic f in (Z/p^k)[x] of degree d of the
    number of roots mod p^k, for small (p, d, k); compared with the residue-class
    recurrence m_d(t) = p^-1 max sum_j m_{a_j}(t - a_j) (partitions of d into at
    most p parts), m_d(t) = 1 for t <= 0, M_d(k) = p^k m_d(k).
(b) Sweep of the theorem's iff statement, computed from that recurrence:
    M_d(k+d) = p^(d-1) M_d(k)  <=>  k >= v_p((d-1)!)  for the listed p, d, k.
(c) Recount of the binary exceptional triples (q, e, k) with q < 64 used in the
    proof, and of which of them satisfy the three conditions of the uniform
    argument.
The theorem's proof does not use (a) or (b); (c) re-derives the finite case
list on which the proof's last step relies.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product


def vp_fact(n, p):
    v, q = 0, p
    while q <= n:
        v += n // q
        q *= p
    return v


def brute_M(p, d, k):
    mod = p ** k
    best = 0
    for coeffs in product(range(mod), repeat=d):  # f = x^d + c_{d-1}x^{d-1} + ... + c_0
        cnt = 0
        for x in range(mod):
            y = 1
            for c in coeffs:
                y = (y * x + c) % mod
            cnt += (y == 0)
        best = max(best, cnt)
    return best


def make_m(p):
    @lru_cache(None)
    def m(d, t):
        if t <= 0:
            return Fraction(1)
        # best[c][j]: max sum of m_a(t-a) over multisets of c parts summing to j
        NEG = None
        best = [[NEG] * (d + 1) for _ in range(min(p, d) + 1)]
        best[0][0] = Fraction(0)
        for c in range(1, min(p, d) + 1):
            for j in range(1, d + 1):
                cand = NEG
                for a in range(1, j + 1):
                    prev = best[c - 1][j - a]
                    if prev is None:
                        continue
                    val = prev + m(a, t - a)
                    if cand is None or val > cand:
                        cand = val
                best[c][j] = cand
        return max(best[c][d] for c in range(1, min(p, d) + 1) if best[c][d] is not None) / p
    return m


def main():
    # (a) brute force vs recurrence
    cases = [(2, d, k) for d in (1, 2, 3) for k in range(1, 6)] + \
            [(2, 4, k) for k in range(1, 5)] + [(2, 5, k) for k in range(1, 4)] + \
            [(3, 2, k) for k in range(1, 5)] + [(3, 3, k) for k in range(1, 4)] + \
            [(3, 4, k) for k in range(1, 3)] + [(5, 2, k) for k in range(1, 4)] + \
            [(5, 3, k) for k in range(1, 3)]
    for p, d, k in cases:
        m = make_m(p)
        assert brute_M(p, d, k) == m(d, k) * p ** k, (p, d, k)
    print(f"(a) brute force agrees with the recurrence in {len(cases)} cases")

    # (b) sweep of the iff statement
    sweep = {2: (24, 70), 3: (18, 50), 5: (14, 40), 7: (12, 36)}
    total = 0
    for p, (dmax, kmax) in sweep.items():
        m = make_m(p)
        for d in range(1, dmax + 1):
            kap = vp_fact(d - 1, p)
            for k in range(0, kmax + 1):
                holds = (m(d, k + d) == m(d, k) / p)
                assert holds == (k >= kap), (p, d, k, kap)
                total += 1
    print(f"(b) iff statement holds in all {total} (p,d,k) sweep cases")

    # (c) exceptional binary triples
    kap2 = lambda n: vp_fact(n - 1, 2)
    triples, bad = [], []
    for q in range(1, 64):
        for e in range(q + 1, 2 * q):
            d, b = e + q, 2 * q - e
            for k in range(kap2(d), kap2(e) + e - q):
                triples.append((q, e, k))
                r, L = k - q, -(-3 * q // 2)
                ok = r - b >= kap2(q) and r <= kap2(q) + q and vp_fact(L - 1, 2) < r - b
                if not ok:
                    bad.append((q, e, k))
    m2 = make_m(2)
    for q, e, k in bad:
        ratio = m2(q, k + e) / m2(q, k)
        assert ratio <= Fraction(q, q + e)
        print("   direct case", (q, e, k), "ratio", ratio, "q/d", Fraction(q, q + e))
    print(f"(c) {len(triples)} exceptional triples with q<64; {len(bad)} need the direct check")


if __name__ == "__main__":
    main()
