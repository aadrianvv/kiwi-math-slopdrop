#!/usr/bin/env python3
"""Exhaustive exact audit for inward deficits of total <=4 in the spatial cube.
Uses polynomial coefficient tuples in ascending order, no external packages.
"""
from collections import Counter
from itertools import combinations_with_replacement, permutations, product

S = ((1,1,-1,-1), (1,-1,1,-1), (1,-1,-1,1))
def add(p,q):
    r = [0]*max(len(p),len(q))
    for src in (p,q):
        for i,v in enumerate(src):
            r[i] += v
    return tuple(r)
def mul(p,q):
    r = [0]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            r[i+j] += x*y
    return tuple(r)
def det3(A):
    result = (0,)
    for perm in permutations(range(3)):
        inv = sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
        term = ((-1)**inv,)
        for i in range(3):
            term = mul(term,A[i][perm[i]])
        result = add(result,term)
    return result
def minors(pattern):
    cells = Counter(pattern)
    vals = []
    for omit in range(4):
        A = [[(-S[i][j]*cells[4*i+j], S[i][j]) for j in range(4) if j!=omit]
              for i in range(3)]
        vals.append(mul(((-1)**(omit+1),),det3(A)))
    return vals
def orbit(pattern):
    cols = list(zip(*S))
    labels = set()
    for perm in permutations(range(3)):
        for f,g in product((-1,1), repeat=2):
            signs = (f,g,f*g)
            image = [cols.index(tuple(signs[i]*c[perm[i]] for i in range(3))) for c in cols]
            labels.add(tuple(sorted(4*perm.index(k//4)+image[k%4] for k in pattern)))
    return labels
def is_multiple(p,q):
    p = list(p)
    for k in reversed(range(len(p)-len(q)+1)):
        a,b = divmod(p[k+len(q)-1],q[-1])
        if b:
            return False
        for i,t in enumerate(q):
            p[k+i] -= a*t
    return not any(p)

# Patterns are row-major indices, zero-based.
odd = (1,1,4,10)
even = (1,2,4,10)
O,E = orbit(odd),orbit(even)
assert len(O)==len(E)==24 and O.isdisjoint(E)
assert minors(odd)==[(0,2,-2,4),(0,1,-2,4),(0,2,-4,4),(-2,5,-8,4)]
assert minors(even)==[(0,1,-4,4),(0,2,-4,4),(0,1,-2,4),(-1,4,-6,4)]

counts = Counter()
for d in range(5):
    for pat in combinations_with_replacement(range(12),d):
        p = minors(pat)
        total = (0,)
        for q in p:
            assert q[3]==4
            total = add(total,q)
        assert total[2:]==(-4*d,16)
        if all(q[0]==0 for q in p):
            counts["rank deficient"] += 1
        elif d==3:
            assert any(all(is_multiple(q,r) for q in p) for r in ((-1,2),(1,-2,4)))
            counts["three units: growing gcd"] += 1
        elif d==4 and pat in O:
            assert total==(-2,10,-16,16)
            counts["odd candidate"] += 1
        elif d==4 and pat in E:
            assert total==(-1,8,-16,16)
            counts["even candidate"] += 1
        else:
            assert d==4
            assert total[::-1] < (16,-16,8,-1)
            counts["four units: smaller"] += 1

assert counts == {"rank deficient":1544, "three units: growing gcd":24,
                  "odd candidate":24, "even candidate":24, "four units: smaller":204}
print("All",sum(counts.values()),"patterns checked.")
for case in sorted(counts):
    print(case, counts[case])
