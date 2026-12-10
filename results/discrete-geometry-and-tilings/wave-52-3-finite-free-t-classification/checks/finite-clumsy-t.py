#!/usr/bin/env python3
"""Exploratory finite board search for arXiv:2203.06675 Question 4.4.
Quarter-turns only, no reflection. An exhaustive bounded search when run to completion;
not itself a classification of all a,b.
"""
import argparse
from collections import Counter

def build(a,b):
    n=2*a+b+1
    s={(i,0) for i in range(2*a+1)}|{(a,j) for j in range(1,b+1)}
    seen=set()
    placements=[]
    covers=[0]*(n*n)
    for rot in range(4):
        dx=min(x for x,y in s);dy=min(y for x,y in s)
        t=tuple(sorted((x-dx,y-dy) for x,y in s))
        if t not in seen:
            seen.add(t)
            for x in range(n-max(u for u,v in t)):
                for y in range(n-max(v for u,v in t)):
                    cells=tuple((u+x)*n+(v+y) for u,v in t)
                    mask=1<<len(placements)
                    placements.append((rot,x,y,cells))
                    for c in cells:
                        covers[c]|=mask
        s={(-y,x) for x,y in s}
    adj=[]
    for _,_,_,cells in placements:
        bits=0
        for c in cells:bits|=covers[c]
        adj.append(bits)
    return placements,adj

def search(a,b,cap):
    placements,adj=build(a,b)
    n=len(placements)
    allmask=(1<<n)-1
    def choice(survivors,depth):
        if not survivors:return ()
        if not depth:return None
        if depth==1:
            for j in bits(survivors):
                if survivors&~adj[j]==0:return (j,)
            return None
        v=min(bits(survivors),key=lambda j:(survivors&adj[j]).bit_count())
        for j in sorted(bits(survivors&adj[v]),key=lambda j:-(survivors&adj[j]).bit_count()):
            tail=choice(survivors&~adj[j],depth-1)
            if tail is not None:return (j,)+tail
        return None
    for target in range(1,cap+1):
        ids=choice(allmask,target)
        if ids is not None:
            chosen=[placements[i] for i in ids]
            occupied={c for _,_,_,cells in chosen for c in cells}
            assert len(occupied)==len(ids)*(2*a+b+1)
            assert all(any(c in occupied for c in t[3]) for t in placements)
            return len(ids),[t[:3] for t in chosen]
    return None

def bits(x):
    while x:
        l=x&-x
        yield l.bit_length()-1
        x-=l

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--max-b',type=int,default=10)
    p.add_argument("--max-a",type=int,default=None)
    p.add_argument("--min-b",type=int,default=1)
    p.add_argument('--cap',type=int,default=5)
    opts=p.parse_args()
    for b in range(opts.min_b,opts.max_b+1):
        for a in range(1,(opts.max_a or opts.max_b)+1):
            print(a,b,search(a,b,opts.cap),flush=True)
