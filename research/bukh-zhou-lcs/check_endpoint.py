#!/usr/bin/env python3
"""Independent finite sanity checks for ENDPOINT.md; not a proof by search."""

from bisect import bisect_left
from fractions import Fraction
from itertools import combinations, permutations, product


def lcs(first, second):
    # Every word here is an ordering of a set; the sets can differ.
    pos = {x:i for i, x in enumerate(second)}
    tails = []
    for x in first:
        if x not in pos:
            continue
        i = bisect_left(tails, pos[x])
        if i == len(tails):
            tails.append(pos[x])
        else:
            tails[i] = pos[x]
    return len(tails)


def atom(p, label, template):
    i, a, g = label
    out = []
    b = len(template)
    for h, order in enumerate(template):
        for x in order:
            y = (g*b+h-2*i*x) % p
            z = (a-i*i*x-i*y) % p
            out.append((x, y, z))
    assert len(set(out)) == p*b
    return tuple(out)


def different_labels():
    tested, peak = 0, 0
    for p in (3, 5, 7):
        for t in range(1, p+1):
            b = p//t
            base = [tuple(range(p))]*b
            labs = list(product(range(p), range(p), range(t)))
            words = {z:atom(p,z,base) for z in labs}
            for h, j in combinations(labs, 2):
                common = set(words[h]) & set(words[j])
                if h[0] == j[0]:
                    assert not common
                for i in (h[0], j[0]):
                    # At most one common letter per secondary value:
                    # changing any within-bin order cannot affect LCS.
                    values = {(2*i*x+y) % p for x, y, z in common}
                    assert len(values) == len(common)
                cost = lcs(words[h], words[j])
                peak = max(peak, cost)
                assert cost <= 2
                tested += 1
    print("different-label pairs:", tested, "maximum cost:", peak)


def equal_label():
    # A fixed atom relabels (secondary offset, x) bijectively.
    p, tested = 3, 0
    perms = list(permutations(range(p)))
    paircost = {(a,b):lcs(a,b) for a,b in product(perms, repeat=2)}
    for b in range(1, p+1):
        templates = list(product(perms, repeat=b))
        words = {z:atom(p,(1,2,0),z) for z in templates}
        for z, w in product(templates, repeat=2):
            assert lcs(words[z], words[w]) == sum(paircost[e] for e in zip(z,w))
            tested += 1
    print("equal-label template pairs:", tested)


def path(m, weight):
    row = [0]*m
    for i in range(m):
        for j in range(m):
            row[j] = max(row[j], row[j-1] if j else 0)+weight(i,j)
    return row[-1]


def projection():
    # Toy model: 3 blocks, 3 letters per block, two singleton
    # secondary groups (one secondary value discarded), changing templates.
    p, t, N = 3, 2, 3
    labels = list(product(range(p), range(p), range(t)))
    templates = [(w,) for w in permutations(range(p))]
    table = {(l,z):atom(p,l,z) for l in labels for z in templates}
    tested = 0
    for idx, labs in enumerate(product(labels, repeat=N)):
        zs = [templates[(idx//(6**i)) % 6] for i in range(N)]
        blocks = [table[labs[i],zs[i]] for i in range(N)]
        word = [(i % 2, v) for i in range(N) for v in blocks[i]]
        def weight(i,j):
            if i == j or (i-j) % 2:
                return 0
            return 2 if labs[i] != labs[j] else lcs(zs[i][0],zs[j][0])
        for a,b in combinations(range(len(word)+1),2):
            score = path(b-a,lambda i,j: i != j and word[a+i] == word[a+j])
            left, right = a//p, (b-1)//p
            size = right-left+1
            if score:
                assert b-a >= p and size*p <= 3*(b-a)
                bound = path(size,lambda i,j: weight(i+left,j+left))
                assert score <= bound
            tested += 1
    print("interval projections in toy model:", tested)


def constants():
    t, C, D = 2**30, 2**1600, 2**20
    # e < 3 in the per-index event-weight series of Lemma 5.
    r = Fraction(256*3,D)
    assert 32*r/(1-r) < Fraction(1,4)
    assert 1024-212*(3-1) >= 1
    assert (2*t)**12 < 2**512
    assert Fraction(32*3072,2**20) == Fraction(3,32)
    assert (2**20)**3 == t**2
    assert 32*(24*t+3)+Fraction(3,32)*C <= C
    assert 128**2 < 32**3
    print("local lemma, template and contraction constants: passed")


if __name__ == "__main__":
    constants()
    different_labels()
    equal_label()
    projection()

