"""Exact track DP for Spahn--Zeilberger. --check replays against exhaustive permutations."""
from itertools import product, permutations
from math import factorial
import argparse

def compositions(total, limits):
    if len(limits) == 1:
        if 0 <= total <= limits[0]:
            yield (total,)
        return
    for q in range(max(0, total-sum(limits[1:])), min(total, limits[0])+1):
        for suffix in compositions(total-q, limits[1:]):
            yield (q,) + suffix

def track_count(n, r, s, absolute=False):
    if n < 0 or r <= 0 or s <= 0:
        raise ValueError("Require n>=0 and r,s>0")
    if min(n-r,n-s) <= 0:
        return factorial(n)
    caps = tuple((n+r-1-j)//r for j in range(r))
    start = {0}
    next_cut = 0
    for i in range(s):
        next_cut += (n+s-1-i)//s
        start.add(next_cut)
    zero = (0,)*r
    null = (0,)*(r+1)
    old = {zero: {zero: (1,) + zero}}
    for load in range(1, n+1):
        cur = {}
        restart = load-1 in start
        for w in compositions(load, caps):
            predecessors = tuple(
                old[w[:j]+(w[j]-1,)+w[j+1:]] if w[j] else {}
                for j in range(r)
            )
            plane = {}
            for z in product(*(range(1, x+1) if x else (0,) for x in w)):
                accum = []
                count = 0
                for j in range(r):
                    if z[j]:
                        one = predecessors[j].get(z[:j]+(z[j]-1,)+z[j+1:], null)[0]
                        f = one if restart else one - predecessors[j].get(z, null)[j+1]
                    else:
                        one = f = 0
                    accum.append(f)
                    count += 2*f-one if absolute else f
                if count or any(accum):
                    plane[z] = (count, *accum)
            cur[w] = plane
        old = cur
    facts = tuple(factorial(i) for i in range(max(caps)+1))
    result = 0
    for z, row in old[caps].items():
        term = row[0]
        for x in z:
            term *= facts[x]
        result += term
    return result

def brute(n, r, s):
    a=b=0
    for p in permutations(range(n)):
        diffs = {p[i+r]-p[i] for i in range(n-r)}
        a += s not in diffs
        b += s not in diffs and -s not in diffs
    return a,b

def replay():
    checks = 0
    for n in range(9):
        for r in range(1,5):
            for s in range(1,5):
                assert tuple(track_count(n,r,s,v) for v in (False,True)) == brute(n,r,s), (n,r,s)
                checks += 2
    print(f"{checks} signed/absolute counts versus exhaustive permutations through n=8: passed")
    known = {
        10: (2080990,1110928),
        15: (654139144158,301974271248),
        20: (1132124282036449570,490725684463001488),
    }
    for n in (10,15,20,25,30):
        pair=tuple(track_count(n,3,3,v) for v in (False,True))
        if n in known:
            assert pair==known[n], (n,pair)
        print(n,*pair)
    print("Both OEIS tabulations agree at n=10,15,20.")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int, nargs="?")
    p.add_argument("--r", type=int, default=3)
    p.add_argument("--s", type=int, default=3)
    p.add_argument("--absolute", action="store_true")
    p.add_argument("--check", action="store_true")
    opt = p.parse_args()
    if opt.check:
        replay()
    elif opt.n is not None:
        print(track_count(opt.n,opt.r,opt.s,opt.absolute))
    else:
        p.error("provide n or --check")
