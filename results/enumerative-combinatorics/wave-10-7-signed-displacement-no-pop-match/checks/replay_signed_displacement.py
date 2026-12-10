from itertools import permutations, product, combinations
from collections import Counter
from math import factorial

def trans(k,state):
    U,V=map(set,state)
    for h in range(1-k,2+k):
        if (h<=0 and h not in U) or (h>0 and h in V): continue
        a,b=U.copy(),V.copy()
        (a.remove if h<=0 else b.add)(h)
        if 1 not in b: a.add(1)
        u=tuple(sorted(t-1 for t in a))
        v=tuple(sorted(t-1 for t in b if t>1))
        if (not u or u[0]>=1-k) and sum(v)-sum(u)<=k:
            yield u,v
def matrix(k,ns):
    orig=((),()); S=Counter({orig:1}); out=[1]
    for _ in range(ns):
        T=Counter()
        for state,v in S.items():
            for new in trans(k,state): T[new]+=v
        S=T
        out.append(S[orig])
    return out
M={k:matrix(k,8) for k in range(10)}
assert M[2]==[1,1,2,6,12,25,57,124,268]
for n in range(9):
    C=Counter()
    for P in permutations(range(1,n+1)):
        z=b=0
        for i,j in enumerate(P,1): z+=j-i;b=max(b,z)
        C[b]+=1
    for k,W in M.items():
        assert W[n]==sum(v for b,v in C.items() if b<=k),(k,n)
        if n>=4 and k>=3 and (n-1)**2//4<=k<n*n//4:
            assert factorial(n)//2 < W[n] < factorial(n)
print("All n=0..8: transfer agrees with brute displacement counts at k=0..9")
def compositions(n):
    if n==0: yield ()
    for p in (1,2,3):
        if p<=n:
            for c in compositions(n-p): yield p,*c
assert [sum(sum(a==b for a,b in zip(w,w[1:])) for w in compositions(n)) for n in range(2,6)]==[1,2,6,14]
# Every four-element poset has a topological ordering. Along that order it is a
# transitive subset of the six possible forward comparisons.
E=list(combinations(range(4),2)); counts=set()
for mask in range(1<<6):
    S={e for j,e in enumerate(E) if mask>>j&1}
    if any((a,c) not in S for a,b in S for b2,c in S if b==b2): continue
    counts.add(sum(all(p.index(a)<p.index(b) for a,b in S) for p in permutations(range(4))))
assert 10 not in counts
print("Four-element poset extension counts:",sorted(counts))
