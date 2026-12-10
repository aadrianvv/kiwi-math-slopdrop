#!/usr/bin/env python3
"""Compare the folded strip predicate with literal multiset comparisons."""
from collections import Counter
import itertools,random

def literal(m,n,marks):
    hist=set()
    for x in range(n):
        for y in range(m):
            prof=tuple(sorted(max(abs(x-a),abs(y-b)) for a,b in marks))
            if prof in hist:return False
            hist.add(prof)
    return True

def folded(m,n,marks):
    masks=[[] for _ in range(n)]
    for x,y in marks:masks[x].append(y)
    if not marks:return n*m==1
    L=min(t for t,x in enumerate(masks) if x)
    R=max(t for t,x in enumerate(masks) if x)
    if L>m-2 or R<n-1-(m-2):return False   # unresolving end column
    if R-L<2*m-1:return literal(m,n,marks)
    def get(x):return len(masks[x]) if 0<=x<n else 0
    q=max((t for t in range(L,R+1) if get(t)!=get(L+R-t)),default=None)
    def around(x,y):
        v=[0]*m
        for t in range(max(0,x-m+1),min(n-1,x+m-1)+1):
            for b in masks[t]:
                v[max(abs(x-t),abs(y-b))]+=1
        return tuple(v)
    hist=[set(around(x,y) for y in range(m)) for x in range(n)]
    if any(len(s)!=m for s in hist):return False
    for x in range(n):
        z=L+R-x
        if x<z<n and (q is None or q-x<m) and not hist[x].isdisjoint(hist[z]):
            return False
    return True

if __name__=='__main__':
    rng=random.Random(222942)
    total=0
    success=0
    for m in range(3,10):
        for n in range(4*m-4,4*m+11):
            cells=list(itertools.product(range(n),range(m)))
            for _ in range(60):
                S=rng.sample(cells,rng.randrange(len(cells)+1))
                answer=literal(m,n,S)
                assert folded(m,n,S)==answer,(m,n,S)
                total+=1
                success+=answer
    print('Random arbitrary landmark sets:',total,'; resolving:',success)
    # Partial masks from one width-three exact example [all row-0 cells] always
    # distinguish within columns; mixed symmetric/asymmetric sentinels must agree
    # with the direct all-vertex procedure whether they overall resolve or not.
    for n in range(8,36):
        base={(x,0) for x in range(n)}
        for side in [0,1,2]:
            for q in range(n):
                new=base|{(q,1)}
                if side==1:new|={(n-1-q,2)}
                if side==2:new|={(n-1-q,1)}
                assert folded(3,n,new)==literal(3,n,new),(n,side,q)
    print('Structured reflection checks:',sum(3*n for n in range(8,36)))
