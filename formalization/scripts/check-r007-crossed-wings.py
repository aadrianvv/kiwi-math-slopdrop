"""Exhaustive exact crossing check; Python 3 standard library only."""
import argparse
from collections import Counter, defaultdict
from itertools import accumulate
from math import isqrt


def parts(n, bound=None):
    if n == 0:
        yield ()
        return
    for first in range(min(n, n if bound is None else bound), 0, -1):
        for rest in parts(n - first, first):
            yield (first,) + rest


def transpose(p):
    return tuple(sum(r >= j for r in p) for j in range(1, max(p, default=0)+1))


def code(p):
    cols = transpose(p)
    d = sum(r >= j for j, r in enumerate(p, 1))
    v, w = Counter(cols[d:]), Counter(p[d:])
    return (d, tuple(v[j] for j in range(1, d+1)), tuple(w[j] for j in range(1, d+1)))


def weight(a):
    return sum(i*k for i, k in enumerate(a, 1))


def caps(a):
    return tuple(sum(min(i,k)*x for i,x in enumerate(a,1)) for k in range(1,len(a)+1))


def dominates(rows, cols):
    # row sums on the original diagrams; implicit trailing zeros
    return all(x >= y for x,y in zip(rows,cols))


def check(n):
    P = tuple(parts(n))
    codes = {code(p): p for p in P}
    assert len(codes) == len(P)
    rows = {p: tuple(accumulate(p+(0,)*(n-len(p)))) for p in P}
    bins, ordered, wings = defaultdict(list), Counter(), defaultdict(set)
    for (d,x,y),p in codes.items():
        assert d*d+weight(x)+weight(y)==n
        wings[d, weight(x)].add(x)
        wings[d, weight(y)].add(y)
        c = dominates(rows[transpose(p)],rows[p])
        assert c == dominates(caps(y),caps(x))
        if c: bins[d,weight(x)].append((x,y))
    total=0
    for (d,x,y),p in codes.items():
        for (e,z,w),q in codes.items():
            if dominates(rows[p],rows[q]):
                total += 1
                if d == e: ordered[d,weight(x),weight(z)] += 1
    image=set()
    for (d,_),v in bins.items():
        for x,y in v:
            for z,w in v:
                pair=codes[d,y,z],codes[d,x,w]
                assert dominates(rows[pair[0]],rows[pair[1]]) and pair not in image
                image.add(pair)
    F={}
    def f(d,u,v):
        key=d,u,v
        if key not in F: F[key]=sum(dominates(caps(a),caps(b)) for a in wings[d,u] for b in wings[d,v])
        return F[key]
    for d in range(isqrt(n)+1):
        h=n-d*d
        for u in range(h+1):
            for v in range(h+1):
                assert ordered[d,u,v] == f(d,u,v)*f(d,h-v,h-u)
    C=sum(map(len,bins.values()))
    assert total >= len(image) == sum(len(v)**2 for v in bins.values())
    assert len(image)*(isqrt(n)+1)*(n+1) >= C*C
    assert total*(isqrt(n)+1)*(n+1)**3 >= len(P)**2
    return (n,len(P),C,len(image),total)

if __name__=="__main__":
    a=argparse.ArgumentParser()
    a.add_argument("--max-n",type=int,default=18)
    args=a.parse_args()
    print("n partitions conjugate_good matched_image ordered_comparable")
    for n in range(args.max_n+1):
        print(*check(n))
