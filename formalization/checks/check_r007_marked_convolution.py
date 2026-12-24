#!/usr/bin/env python3
"""Exhaustive integer consistency check: crossed marked partition convolution vs literal ordered dominance."""
from collections import Counter, defaultdict
from functools import lru_cache
import sys

def partitions(n, cap=None):
    if n == 0:
        yield ()
        return
    for j in range(min(n, n if cap is None else cap), 0, -1):
        for rest in partitions(n-j, j):
            yield (j,)+rest

def wings(p):
    d = sum(k <= v for k,v in enumerate(p,1))
    cols = tuple(sum(v >= j for v in p) for j in range(1,d+1))
    def diff(t):
        return tuple(v-(t[j+1] if j+1 < d else d) for j,v in enumerate(t))
    return d,diff(p[:d]),diff(cols)

def sufficient_bias(x,y):
    if not x:
        return 0,0
    H = tuple(sum(min(k,j)*(u-v) for j,(u,v) in enumerate(zip(x,y),1)) for k in range(1,len(x)+1))
    return H[-1], max(-(h//k) for k,h in enumerate(H,1))

def literal(p,q):
    s=t=0
    for k in range(max(len(p),len(q))):
        s += p[k] if k<len(p) else 0
        t += q[k] if k<len(q) else 0
        if s<t: return False
    return True

def check(N=18):
    bins=defaultdict(Counter)
    ah=defaultdict(set)
    for a in range(2*N+1):
        for p in partitions(a):
            d,x,y=wings(p)
            h,b=sufficient_bias(x,y)
            assert (a-d*d-h)%2==0
            bins[d,a,h][b]+=1
            ah[d].add((a,h))
    @lru_cache(None)
    def count(d,a,h,b):
        if d==0: return int(a==0 and h==0)
        return sum(m for j,m in bins.get((d,a,h),{}).items() if j<=b)
    for n in range(N+1):
        ps=list(partitions(n))
        tails=set()
        for p in ps:
            D,x,y=wings(p)
            for d in range(D+1):
                tails.add((d,D-d,x[d:],y[d:]))
        S=0
        for d,w,x,y in tails:
            Delta=2*d*w+w*w+sum((d+i)*(u+v) for i,(u,v) in enumerate(zip(x,y),1))
            plus, minus=w+sum(x),-w-sum(y)
            for a,h in ah[d]:
                if a>2*n-Delta: continue
                S += (1+(w>0))*count(d,a,h,plus)*count(d,2*n-Delta-a,h+Delta,minus)
        actual=sum(literal(p,q) for p in ps for q in ps)
        assert S==actual,(n,S,actual)
        print(n,len(ps),S)
if __name__=="__main__":
    check(int(sys.argv[1]) if len(sys.argv)>1 else 18)
