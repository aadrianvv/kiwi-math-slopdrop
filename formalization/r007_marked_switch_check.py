#!/usr/bin/env python3
"""Exhaustive finite sanity check for R007-SIZE-PRESERVING-SWITCH.md.
No external packages. Tests all partitions in all exact fibers through
the requested size, with marked indices (not only the total counts).
"""
from collections import defaultdict
from functools import lru_cache
from math import isqrt
import argparse

@lru_cache(maxsize=None)
def fibers(d, n):
    def generate(j, left, x, y):
        if j == d + 1:
            if left == 0:
                yield (tuple(x), tuple(y))
            return
        for a in range(left // j + 1):
            for b in range((left - j*a) // j + 1):
                yield from generate(j+1, left-j*(a+b), x+[a], y+[b])
    if n < d*d:
        return ()
    return tuple(generate(1, n-d*d, [], []))

def passes(v, t):
    x, y = v
    d = len(x)
    return all(sum(min(k,j)*(b-a) for j,(a,b) in enumerate(zip(x,y),1)) >= k*t
               for k in range(1,d+1))

def check(n, t):
    totals = [0,0,0,0,0]
    for d in range(isqrt(n)+1):
        values = fibers(d,n)
        domain = set(values)
        target_marks = set()
        prior = [v for v in values if passes(v,0)]
        robust = [v for v in values if passes(v,t)]
        for x,y in robust:
            for j in range(1,d+1):
                if 2*j >= d and y[j-1] >= t:
                    target_marks.add((x,y,j))
        seen=set()
        for x,y in prior:
            for j in range(1,d+1):
                if 2*j < d or x[j-1] < t:
                    continue
                a,b=list(x),list(y)
                a[j-1]-=t
                b[j-1]+=t
                a,b=tuple(a),tuple(b)
                assert (a,b) in domain and (a,b,j) in target_marks
                assert (a,b,j) not in seen
                seen.add((a,b,j))
        row=(len(values),len(prior),len(robust),len(seen),len(target_marks))
        totals=[u+v for u,v in zip(totals,row)]
    return totals

if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-n',type=int,default=30)
    p.add_argument('--max-t',type=int,default=3)
    args=p.parse_args()
    checks=0
    for n in range(args.max_n+1):
        for t in range(1,args.max_t+1):
            result=check(n,t)
            assert result[3] <= result[4]
            checks+=1
            if n==args.max_n:
                print(dict(n=n,t=t,partitions=result[0],conjugate=result[1],robust=result[2],
                           source_marks=result[3],target_marks=result[4]))
    print('passed area/margin fibers:',checks)
