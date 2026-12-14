"""Verify the finite planar projection lemma for Heller's rank-three function.
Python 3.9+; standard library only.  Run: python verify-column-projections.py.
The LP dual multipliers are found by finite enumeration with rational checks,
not by an external optimizer.
"""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement


def det(p,q): return abs(p[0]*q[1]-p[1]*q[0])


def dirs(d,h,a):
    k=d//h
    return [(x,y) for x in range(-d,d+1) for y in range(k+1) if (y>0 or x>0) and abs(k*x-a*y)<=d]


def vertices(S):
    # One representative of each opposite pair of vertices of conv(+-S).
    pts=sorted(S+tuple((-x,-y) for x,y in S))
    def half(T):
        R=[]
        for x,y in T:
            while len(R)>1:
                a,b=R[-2]; m,n=R[-1]
                if (m-a)*(y-b)>(n-b)*(x-a): break
                R.pop()
            R.append((x,y))
        return R
    return set(S)&(set(half(pts))|set(half(pts[::-1])))


def poly(d,h,a):
    k=d//h; p=(h,0); q=(a,k)
    # Keep both distinguished representatives. Vertex-pair deletions suffice.
    seen=set()
    def descend(S):
        if S in seen: return
        seen.add(S)
        V=vertices(S)
        if all(det(P,Q)<=d for P,Q in combinations(V,2)):
            yield S
        for u in V-{p,q}:
            yield from descend(tuple(r for r in S if r!=u))
    yield from descend(tuple(sorted(dirs(d,h,a))))


def check(S,d):
    # Upper bound for half the summed normalized fiber lengths.
    cap={p:F(1,max(det(p,q)for q in S)) for p in S}
    for p in S: cap[p]=min(cap[p], F(2,d))
    val=F(1,d)+sum(cap.values())
    if val<3:return val
    # Add up to two weighted triple constraints and pay any positive
    # remaining coefficients from the individual length caps.
    L=list(combinations(S,3))+[None]
    for T1,T2 in combinations_with_replacement(L,2):
        for a,b in [(F(1,j),F(1,k)) for j in (2,3,4) for k in (2,3,4)]:
            B={p:1 for p in S}
            base=F(1,d)
            for T,t in [(T1,a),(T2,b)]:
                if T:
                    i,j,k=T
                    for u,v in [(i,det(j,k)),(j,det(k,i)),(k,det(i,j))]:B[u]-=v*t
                    base+=2*t
            r=base+sum(max(0,B[p])*cap[p] for p in S)
            if r<3:return r
    raise AssertionError((d,S))


for d in range(2,15):
    results=[]
    for h in range(1,d+1):
        if d%h==0:
            k=d//h
            for a in range(k//2+1):
                for P in poly(d,h,a):
                    results.append(check(P,d))
    if max(results)>F(215,72): raise ArithmeticError(d)
    print(d,len(results),max(results),flush=True)

