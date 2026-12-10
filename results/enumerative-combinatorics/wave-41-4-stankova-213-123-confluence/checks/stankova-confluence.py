#!/usr/bin/env python3
"""All critical peaks for Stankova's rewriting; uses only stdlib."""
from itertools import combinations, permutations
from functools import lru_cache

def children(p,f):
    out=set()
    for i,j,k in combinations(range(len(p)),3):
        if f[k] <= p[j] < p[i] < p[k]:
            q=list(p); q[i],q[j]=q[j],q[i]; out.add(tuple(q))
    return out

def inv(p):
    return sum(a>b for a,b in combinations(p,2))

def floors(n,a=()):
    if len(a)==n:
        yield a
        return
    for b in range(a[-1] if a else 1,len(a)+2):
        yield from floors(n,a+(b,))

# First replay: exhaustive shapes and all complete terminal sets on ≤6 dots.
for n in range(1,7):
    perms=list(permutations(range(1,n+1)))
    nf=nt=np=0
    for f in floors(n):
        nf+=1
        @lru_cache(None)
        def term(p):
            moves=children(p,f)
            assert all(inv(q)<inv(p) for q in moves)
            return frozenset().union(*(term(q) for q in moves)) if moves else frozenset([p])
        for p in perms:
            if all(x>=y for x,y in zip(p,f)):
                nt+=1
                np+=len(list(combinations(children(p,f),2)))
                assert len(term(p))==1, (f,p,term(p))
    print("full replay",n,"shapes",nf,"transversals",nt,"peaks",np)

# Independent minimal-board replay: build only the dots in the two witnesses.
# Check joinability without computing terminal sets and record max join radius.
for n in range(3,7):
    triples=[frozenset(c) for c in combinations(range(n),3)]
    witnesses=[(sorted(s),sorted(t)) for s,t in combinations(triples,2) if len(s|t)==n]
    seen=peak_count=radius=0
    hist={}
    def minfloor(p,c,d):
        # Requirements f[i]≤p[i] at dots, f[k]≤p[j] for each witness.
        f=list(p)
        for i,j,k in (c,d):
            f[k]=min(f[k],p[j])
        for k in range(n-2,-1,-1):
            f[k]=min(f[k],f[k+1])
        return tuple(f)
    # Independent generator calculates suffix witness directly, not all triples.
    def nexts(p,f):
        for j in range(1,n-1):
            limit=max((p[k] for k in range(j+1,n) if p[j]>=f[k]),default=0)
            for i in range(j):
                if p[j]<p[i]<limit:
                    yield p[:i]+(p[j],)+p[i+1:j]+(p[i],)+p[j+1:]
    def levels(start,f):
        d={start:0}; q=[start]
        for p in q:
            for t in nexts(p,f):
                if t not in d:
                    d[t]=d[p]+1
                    q.append(t)
        return d
    for p in permutations(range(1,n+1)):
        for c,d in witnesses:
            if not all(p[j]<p[i]<p[k] for i,j,k in (c,d)):
                continue
            seen+=1
            f=minfloor(p,c,d)
            q,r=[p[:i]+(p[j],)+p[i+1:j]+(p[i],)+p[j+1:] for i,j,k in (c,d)]
            if q==r:
                continue
            peak_count+=1
            assert {q,r}<=set(nexts(p,f))
            Q,R=levels(q,f),levels(r,f)
            both=Q.keys()&R.keys()
            assert both,(p,f,c,d)
            rad=min(max(Q[t],R[t]) for t in both)
            radius=max(radius,rad);hist[rad]=hist.get(rad,0)+1
    print("critical witnesses",n,"witness-pairs",seen,"peaks",peak_count,"max radius",radius,"histogram",hist)
