#!/usr/bin/env python3
"""For nonempty forbidden U/D subsequences, output (r,f,m) for m*x^r/(1-x)^f."""
import argparse
from collections import Counter
import json
from itertools import product


def skeletons(patterns):
    start=(0,)*len(patterns)
    def walk(state,past):
        act=[]
        for c in "UD":
            next_=tuple(i+(p[i]==c) for p,i in zip(patterns,state))
            if all(j<len(p) for j,p in zip(next_,patterns)):
                act.append((c,next_))
        loop=next((c for c,s in act if s==state),None)
        blocks=past+((loop,False),) if loop else past
        yield blocks
        for c,s in act:
            if s!=state:
                yield from walk(s,blocks+((c,True),))
    yield from walk(start,())


def weak_orders(blocks):
    # Labels 0,1 stand for 0 and n, respectively. All other labels are intermediate.
    last={c:max((i for i,(l,fixed) in enumerate(blocks) if c==l),default=-1) for c in 'UD'}
    if min(last.values())<0:
        if not any(fixed for c,fixed in blocks): yield (0,0)
        return
    chains={'U':[],'D':[]}
    at={'U':0,'D':0}; bound=[]; units=[]
    for i,(c,fixed) in enumerate(blocks):
        v=1 if i==last[c] else i+2
        if v!=1: chains[c].append(v)
        if fixed: units.append((at[c],v))
        at[c]=v
        if c=='D': bound.append((at['D'],at['U']))
    units_by_end={}
    for u,v in units: units_by_end.setdefault(v,[]).append(u)
    ur,dr=chains['U'],chains['D']
    levels={0:0}

    def push(i,j,r,f,first=False):
        if i==len(ur) and j==len(dr):
            if first and not units: yield (0,0)
            levels[1]=r+1
            fixed=bool(units_by_end.get(1))
            if all(levels[u]+1==r+1 for u in units_by_end.get(1,())) and all(levels[u]<=levels[v] for u,v in bound):
                yield (r+1,f+(not fixed))
            del levels[1]
            return
        ell=0 if first else r+1
        for a,b in product(range(i,len(ur)+1),range(j,len(dr)+1)):
            if not first and a==i and b==j: continue
            new=ur[i:a]+dr[j:b]
            for v in new: levels[v]=ell
            un=[u for v in new for u in units_by_end.get(v,())]
            if all(u in levels and levels[u]+1==ell for u in un):
                if all(u not in levels or v not in levels or levels[u]<=levels[v] for u,v in bound):
                    yield from push(a,b,ell,f+(not first and not un))
            for v in new: del levels[v]
        # n may coincide with the final group of intermediate labels, not just follow it.
        rem=ur[i:]+dr[j:]
        for v in rem+[1]: levels[v]=ell
        un=[u for v in rem+[1] for u in units_by_end.get(v,())]
        if all(levels[u]+1==ell for u in un) and all(levels[u]<=levels[v] for u,v in bound):
            yield (ell,f+(not first and not un))
        for v in rem+[1]: del levels[v]

    yield from push(0,0,0,0,True)


def generating_terms(patterns):
    P=tuple(dict.fromkeys(patterns))
    if not P: raise ValueError('Specify at least one forbidden pattern')
    if any(set(p)-set('UD') for p in P): raise ValueError('Use U and D')
    if '' in P: return Counter()
    return Counter(t for w in skeletons(P) for t in weak_orders(w))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('pattern', nargs='+')
    a=p.parse_args()
    print(json.dumps([(r,f,m) for (r,f),m in sorted(generating_terms(a.pattern).items())]))
