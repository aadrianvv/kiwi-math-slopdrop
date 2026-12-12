"""Sanity check for Wave 46.7 (MO 402670): binary (s,s+1)-cores and binary s-cores.

Two independent counts for each s:
  brute(s, forb): depth-first search over binary partitions, adding the power-of-two
      part sizes 1, 2, 4, ... in increasing order (each with multiplicity 0..s-1, since a
      part repeated m times has hooks 1..m), and recomputing the full hook multiset of the
      Young diagram from scratch at every node.  Parts up to 4s are allowed (the proof's
      bound is 2(s-1)), so the bound is tested, not assumed.  A branch is cut as soon as a
      forbidden hook occurs: adding longer rows on top never changes existing hooks.
  clipped(s, forb): the entry's clipped-multiplicity formula (block intervals, c_j),
      enumerated over increasing lists of powers <= 2(s-1).
Both include the empty partition.  Also checks the leading-order bounds of the proof:
  lower = (floor(s/(2J'))+1)^J' <= count <= s^J.
"""
import sys
from math import log

def hooks(rows):
    # rows: list of row lengths, weakly decreasing
    if not rows:
        return set()
    conj = [sum(1 for r in rows if r > c) for c in range(rows[0])]
    return {rows[i] - c + conj[c] - i - 1 for i in range(len(rows)) for c in range(rows[i])}

def brute(s, forb):
    powers = []
    p = 1
    while p <= 4 * s:
        powers.append(p); p *= 2
    count = 0
    def dfs(idx, rows):
        nonlocal count
        if idx == len(powers):
            count += 1
            return
        for m in range(0, s):
            new = [powers[idx]] * m + rows
            if m and hooks(new) & forb:
                continue  # a forbidden hook persists in every extension
            dfs(idx + 1, new)
    dfs(0, [])
    return count

def clipped(s, single):
    top = s if single else s + 1
    powers = []
    p = 1
    while p <= 2 * (s - 1):
        powers.append(p); p *= 2
    total = 1  # empty partition
    def ext(start, L, M):
        nonlocal total
        for t in range(start, len(powers)):
            Lj = powers[t]
            j = len(L)  # groups 1..j-1 are L[0..j-1]; new group is j
            Ls = [0] + L  # L_0 = 0
            cj = None
            for i in range(1, j + 2):
                S = sum(M[i - 1:j])
                Li = Ls[i] if i <= j else Lj
                ell = Lj - Li + 1 + S
                if ell <= top:
                    b = s if (single or ell <= s) else s + 1
                    v = b - Lj + Ls[i - 1] - S
                    cj = v if cj is None else min(cj, v)
            if cj is None:
                cj = 10 ** 9
            for m in range(1, cj + 1):
                total += 1
                ext(t + 1, L + [Lj], M + [m])
    ext(0, [], [])
    return total

def main():
    smax = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    pair, single = [], []
    for s in range(1, smax + 1):
        a = brute(s, {s, s + 1}); b = clipped(s, False)
        c = brute(s, {s}); d = clipped(s, True)
        assert a == b and c == d, (s, a, b, c, d)
        J = len([1 for k in range(64) if 2 ** k <= 2 * (s - 1)])
        assert a <= max(1, s ** J) and c <= max(1, s ** J)
        Jp = len([1 for k in range(64) if 2 ** k <= s / 2])
        if Jp:
            lo = (s // (2 * Jp) + 1) ** Jp
            assert lo <= a and lo <= c, (s, lo, a, c)
        pair.append(a); single.append(c)
    print("f_s  (binary (s,s+1)-cores, s=1..%d):" % smax, pair)
    print("c_s  (binary s-cores,       s=1..%d):" % smax, single)
    print("brute force and clipped formula agree for all s <= %d" % smax)

if __name__ == "__main__":
    main()
