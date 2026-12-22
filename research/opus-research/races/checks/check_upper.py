"""Exhaustive check of the quadratic construction (Section 3 of PROOF.md).
For every m in {-1,+1}^H (H<=HMAX) build A,B and verify |hA|-|hB| = m_h for
1<=h<=H, and diameter <= 24(H+1)^2.  Exact integer arithmetic (bitsets).
Usage: python3 check_upper.py [HMAX]   (default 8)."""
import sys, itertools, math

def sumset_sizes(A, H):
    A = sorted(set(A)); base = 0
    for a in A: base |= 1 << a
    cur = 1; out = []
    for h in range(1, H + 1):
        nxt = 0
        for a in A: nxt |= cur << a
        cur = nxt; out.append(bin(cur).count("1"))
    return out

def build(m):
    H = len(m); mm = list(m) + [0, 0]
    gam = {r: mm[r-1] - 2*mm[r] + mm[r+1] for r in range(1, H + 1)}
    def gapset(counts):           # counts[r] gaps of r missing integers
        L = [0]; pos = 0
        for r in sorted(counts):
            for _ in range(counts[r]):
                pos += r + 1; L.append(pos)
        return L, pos
    L1, d1 = gapset({r: max(0, -g) for r, g in gam.items() if g < 0})
    L2, d2 = gapset({r: max(0, g) for r, g in gam.items() if g > 0})
    D = max(d1, d2, 1)
    L1 = L1 + list(range(d1, D + 1)); L2 = L2 + list(range(d2, D + 1))
    t = math.isqrt(D - 1) + 1 if D > 1 else 1
    X = set(range(0, min(t, D + 1))) | {j*t for j in range(D // t + 1)}
    X |= {D - x for x in X}
    assert set(range(2*D+1)) <= {a+b for a in X for b in X}
    M = 3 * D
    def AA(L):
        C = X | {D + l for l in L} | {2*D + x for x in X}
        return {0, 1} | {M + c for c in C}
    return AA(L1), AA(L2), 2 * M

HMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
for H in range(1, HMAX + 1):
    worst = 0
    for m in itertools.product((-1, 1), repeat=H):
        A, B, diam = build(m)
        sa, sb = sumset_sizes(A, H), sumset_sizes(B, H)
        assert [x - y for x, y in zip(sa, sb)] == list(m), (m,)
        assert max(A) <= 24*(H+1)**2 and max(B) <= 24*(H+1)**2
        worst = max(worst, max(max(A), max(B)))
    print(f"H={H}: all {2**H} sign vectors realized exactly; max element {worst} <= {24*(H+1)**2}")
