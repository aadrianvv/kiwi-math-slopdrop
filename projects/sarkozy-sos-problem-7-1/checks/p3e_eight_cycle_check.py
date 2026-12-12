#!/usr/bin/env python3
"""Sanity check for mixed-sign-quartic-loopless-88-and-eight-cycles.md (entry P3e).

SANITY-ONLY: the note proves the eight-cycle classification by hand.  Standard library only.

Part 1. Enumerates proper cyclic words of length 8 in colours 0,1,2 with colour counts
        3,3,2 (colour 2 twice) up to rotation, reversal and exchange of 0,1, and prints the
        alternating counts Delta_j used in the note.
Part 2. Brute force: two sides X, Y (4 integers each, minimum 0, entries <= 14) and three
        allowed sums S; the graph contains EVERY cross pair with sum in S.  Keeps the graphs
        that are a single 8-cycle with sum multiplicities 3,3,2 and prints them up to scaling.
        The note says the only shapes are X=Y={0,1,2,4}, S={2,4,5} and the reflection
        X=Y={0,2,3,4}, S={3,4,6}.
Part 3. Checks the two walk rows of the note's table.
"""
import itertools
from collections import Counter
from math import gcd


def canon(w):
    sw = {0: 1, 1: 0, 2: 2}
    c = []
    for ww in (w, w[::-1]):
        for v in (ww, tuple(sw[x] for x in ww)):
            c += [v[r:] + v[:r] for r in range(8)]
    return min(c)


def part1():
    words = set()
    for w in itertools.product(range(3), repeat=8):
        cnt = Counter(w)
        if cnt[2] != 2 or cnt[0] != 3:
            continue
        if any(w[i] == w[(i + 1) % 8] for i in range(8)):
            continue
        words.add(canon(w))
    out = {}
    for w in sorted(words):
        out["".join(map(str, w))] = [sum((-1) ** i for i in range(8) if w[i] == j) for j in range(3)]
    return out


def part2(K=14):
    sols = set()
    for Xr in itertools.combinations(range(1, K + 1), 3):
        X = (0,) + Xr
        for Yr in itertools.combinations(range(1, K + 1), 3):
            Y = (0,) + Yr
            cnt = Counter(x + y for x in X for y in Y)
            cand = [s for s in cnt if cnt[s] >= 2]
            for S in itertools.combinations(cand, 3):
                if sorted(cnt[s] for s in S) != [2, 3, 3]:
                    continue
                E = [(x, y) for x in X for y in Y if x + y in S]
                adj = {}
                for x, y in E:
                    adj.setdefault(("x", x), []).append(("y", y))
                    adj.setdefault(("y", y), []).append(("x", x))
                if len(adj) != 8 or any(len(v) != 2 for v in adj.values()):
                    continue
                seen, st = {("x", 0)}, [("x", 0)]
                while st:
                    for u in adj[st.pop()]:
                        if u not in seen:
                            seen.add(u)
                            st.append(u)
                if len(seen) != 8:
                    continue
                g = 0
                for t in X + Y:
                    g = gcd(g, t)
                sols.add((tuple(t // g for t in X), tuple(t // g for t in Y),
                          tuple(sorted(s // g for s in S))))
    return sorted(sols)


def walk(word, L):
    """z_{i+1} = L_{w_i} - z_i from z_0 = 0; even i on the first side, odd on the second."""
    z, first, second = 0, [0], []
    for i, c in enumerate(word[:-1]):
        z = L[int(c)] - z
        (second if i % 2 == 0 else first).append(z)
    return first, second


def main():
    ok = True
    w = part1()
    print("Part 1: words and Delta:", w)
    ok &= w == {"01010212": [3, -1, -2], "01012012": [1, -1, 0],
                "01012102": [3, -3, 0], "01021012": [1, 1, -2]}
    s = part2()
    print("Part 2: eight-edge shapes up to scaling:", s)
    ok &= s == [((0, 1, 2, 4), (0, 1, 2, 4), (2, 4, 5)), ((0, 2, 3, 4), (0, 2, 3, 4), (3, 4, 6))]
    rows = {}
    for word, L in (("01010212", (0, -2, 1)), ("01021012", (0, -2, -1))):
        f, sec = walk(word, L)
        pairs = sum(1 for x in f for y in sec if x + y in L)
        rows[word] = (f, sec, pairs)
    print("Part 3: walk rows:", rows)
    ok &= rows == {"01010212": ([0, -2, -4, -3], [0, 2, 4, 1], 8),
                   "01021012": ([0, -2, -3, -1], [0, 2, 1, -1], 10)}
    print("ALL PASS" if ok else "FAIL")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
