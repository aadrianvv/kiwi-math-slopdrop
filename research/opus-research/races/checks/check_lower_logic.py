"""Finite sanity checks of the combinatorial lemmas behind the lower bound
(Section 2 of PROOF.md).  Exact integer arithmetic.  For random normalized
sets A (min 0, gcd 1) it computes minimal word lengths l(x) and canonical
words (shortest, lexicographically largest multiplicity vector, letters
ordered decreasingly) and checks:
  (L1) every sub-multiset of a canonical word is canonical;
  (L2) prod(n_a+1) <= x+1 for canonical words;
  (L3) the strip identity hA' ∩ [0,X) = hA ∩ [0,X) for h0<=h<=H, where A'
       is built exactly as in the proof (letters P of long words, block
       endpoints modulo m with blocks of floor(T/2) positions, and 0),
       whenever the proof's hypotheses hold for the chosen T.
Usage: python3 check_lower_logic.py [trials] [seed]"""
import sys, random, math
from itertools import product

def canon_table(A, X):
    letters = sorted([a for a in A if a > 0], reverse=True)
    idx = {a: i for i, a in enumerate(letters)}
    INF = 10**9
    ell = [INF] * X; can = [None] * X
    ell[0] = 0; can[0] = (0,) * len(letters)
    for x in range(1, X):
        best = None
        for a in letters:
            if a <= x and ell[x - a] < INF:
                l = ell[x - a] + 1
                v = list(can[x - a]); v[idx[a]] += 1; v = tuple(v)
                if best is None or (l, [-t for t in v]) < (best[0], [-t for t in best[1]]):
                    best = (l, v)
        if best: ell[x], can[x] = best
    return letters, ell, can

def check(A, H, X, T, h0, h1, rng):
    letters, ell, can = canon_table(A, X)
    INF = 10**9
    # L1, L2 on a sample of x
    for x in rng.sample(range(X), min(X, 200)):
        if ell[x] >= INF: continue
        v = can[x]
        assert math.prod(t + 1 for t in v) <= x + 1
        for _ in range(20):
            sub = tuple(rng.randint(0, t) for t in v)
            y = sum(s * a for s, a in zip(sub, letters))
            assert can[y] == sub, (A, x, sub)
    # L3
    longw = [can[x] for x in range(X) if h1 <= ell[x] <= H]
    if not longw: return "noLong"
    P = {letters[i] for v in longw for i, t in enumerate(v) if t > 0}
    rep = [max((letters[i] for i, t in enumerate(v) if t >= T), default=None) for v in longw]
    if None in rep: return "hypFail"
    m = max(rep)
    blk = T // 2
    if blk < 1: return "hypFail"
    D = max(A)
    keep = {0} | P
    groups = {}
    for a in A:
        groups.setdefault((a % m, (a // m) // blk), []).append(a)
    for g in groups.values(): keep |= {min(g), max(g)}
    Ap = sorted(keep)
    _, ellp, _ = canon_table(Ap, X)
    for h in range(h0, H + 1):
        s1 = {x for x in range(X) if ell[x] <= h}
        s2 = {x for x in range(X) if ellp[x] <= h}
        assert s1 == s2, (A, h, sorted(s1 ^ s2)[:5])
    return f"ok |A|={len(A)} |A'|={len(Ap)} m={m}"

trials = int(sys.argv[1]) if len(sys.argv) > 1 else 60
rng = random.Random(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
stats = {}
for t in range(trials):
    H = rng.choice([24, 32, 40]); D = rng.randint(12, 45)
    k = rng.randint(1, 6)
    A = {0, D} | set(rng.sample(range(1, D), k))
    if math.gcd(*A) != 1: continue
    T = rng.choice([4, 6, 8]); h0 = H // 2; h1 = h0 - T // 2
    X = min(D * (H // 2), 900)
    r = check(A, H, X, T, h0, h1, rng)
    stats[r.split()[0]] = stats.get(r.split()[0], 0) + 1
print("results:", stats, "(all assertions passed)")
