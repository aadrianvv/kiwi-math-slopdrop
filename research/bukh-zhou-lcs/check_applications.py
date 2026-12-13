#!/usr/bin/env python3
"""Exhaustive small structural checks. The proof does not depend on these."""
from itertools import permutations, product, combinations
from math import isqrt


def slopes():
    tested = thin = 0
    for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        for r in range(1, isqrt(p)+1):
            t = p // (r*r)
            for a in range(p):
                X = {(u+a*v) % p for u in range(r) for v in range(r)}
                for d in range(1, p):
                    H = max(sum((d*x+c) % p < t for x in X) for c in range(p))
                    T = sum((d*u+d*a*v-w) % p == 0
                            for u in range(-r, r+1)
                            for v in range(-r, r+1)
                            for w in range(-t, t+1))
                    assert H <= T
                    tested += 1
                    thin += int(t < r)
    print("slope comparisons:", tested, "including t < r:", thin)


def lists(v):
    def generate(last, chain):
        if chain:
            yield chain
        for a in range(last[0], v):
            for b in range(last[1], v):
                if a != b and (a, b) != last:
                    yield from generate((a, b), chain+[(a, b)])
    return generate((0, 0), [])


def monotone():
    for v in range(2, 7):
        total = 0
        for chain in lists(v):
            used = set().union(*(set(e) for e in chain))
            if len(used) != v:
                continue
            assert len(chain) < 2*v
            ids = list(range(v))
            for a, b in chain:
                old, new = ids[a], ids[b]
                ids = [new if x == old else x for x in ids]
            assert 2*len(set(ids)) <= v  # spanning forest has at least v/2 edges
            total += 1
        assert total <= 16**v
        print("full-support loop-free monotone lists:", v, total)


def longest(m, mark):
    # Maximum weakly increasing list of distinct marked pairs.
    rows = [0]*m
    for a in range(m):
        for b in range(m):
            rows[b] = max(rows[b], rows[b-1] if b else 0)+mark(a,b)
    return rows[-1]


def dynamic_check():
    v = 3
    cells = [(a,b) for a in range(v) for b in range(v) if a != b]
    chains = list(lists(v))
    for mask in range(1 << len(cells)):
        allowed = {e for i, e in enumerate(cells) if (mask >> i) & 1}
        brute = max([0]+[len(c) for c in chains if set(c) <= allowed])
        assert longest(v, lambda a,b: (a,b) in allowed) == brute
    print("all loop-free 3 x 3 masks:", 1 << len(cells))


def block_check():
    m, N = 3, 4
    perms = list(permutations(range(m)))
    def common(x,y):
        return max(j for j in range(m+1)
                   if set(combinations(x,j)) & set(combinations(y,j)))
    cost = {(x,y):common(x,y) for x in perms for y in perms}
    tested = 0
    for blocks in product(perms, repeat=N):
        word = [((a % 2),x) for a,b in enumerate(blocks) for x in b]
        for st in range(len(word)):
            for en in range(st+1, len(word)+1):
                score = longest(en-st, lambda a,b: a != b and word[st+a] == word[st+b])
                if score:
                    assert en-st >= m
                    lo, hi = st//m, (en-1)//m
                    assert (hi-lo+1)*m <= 3*(en-st)
                    def weight(i,j):
                        if (i-j) % 2 or i == j:
                            return 0
                        return cost[blocks[lo+i],blocks[lo+j]]
                    assert score <= longest(hi-lo+1, weight)
                tested += 1
    print("intervals of four parity-tagged permutation blocks:", tested)


if __name__ == "__main__":
    slopes()
    monotone()
    dynamic_check()
    block_check()

