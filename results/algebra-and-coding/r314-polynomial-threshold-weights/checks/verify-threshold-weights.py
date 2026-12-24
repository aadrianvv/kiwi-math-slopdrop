#!/usr/bin/env python3
"""Independent finite checks for the fixed-weight Gray threshold construction."""
from collections import Counter
from itertools import combinations
from math import comb

def bits(x):
    while x:
        a = x & -x
        yield a
        x -= a

def rsubsets(x, r):
    return (sum(b) for b in combinations(bits(x), r))

def allsubsets(x):
    y = x
    while True:
        yield y
        if not y:
            break
        y = (y-1) & x

def construct(m, k, counts):
    # Filter a standard whole-cube binary reflected Gray listing. Neither the
    # recursive proof nor its endpoint formula is used to generate the listing.
    V = [g for j in range(1 << m) if (g := j ^ (j >> 1)).bit_count() == k]
    assert len(set(V)) == len(V) == comb(m, k)
    X,Y,Z,*C = [1 << j for j in range(m,m+13)]
    # Colors 0..3: ordinary. 4..6: near-dense. 7..9: dense (7 reused at start).
    edges = []
    for a,b in zip(V, V[1:]):
        assert (a^b).bit_count() == 2
        t = (a^b).bit_length()
        mask = (1 << t)-1
        h = (a & mask).bit_count()
        assert 1 <= h < t and (b & mask).bit_count() == h
        assert (a|b)&mask == (1 << (h-1))-1 | (3 << (t-2))
        dense = h == t-1
        col = 7+t%3 if dense else 4+t%3 if h==t-2 else 2*(t%2)+h%2
        if dense:
            j = 0 if t == 2 else t-3
            assert (a&b)&mask == mask ^ (1<<(t-1)) ^ (1<<j)
        counts["dense" if dense else "ordinary"] += 1
        edges.append((col,dense))
    for (c,a),(e,b) in zip(edges,edges[1:]):
        assert c != e
        counts["DD" if a and b else "DO" if a else "OD" if b else "OO"] += 1
    # Triples of (new variable, sample, full predicted support among active variables)
    x = V[0]|X|C[7]
    triples = [(x,x,{x})]
    for i,(c,dense) in enumerate(edges):
        a,b = V[i:i+2]
        y,z,u = a|Y|C[c],a|Z|C[c],b|X|C[c]
        triples += [(y,x|y,{x,y}),(z,x|z,{x,z})]
        if dense:
            w = (a&b)|Y|Z|C[c]
            triples += [(w,y|z|w,{y,z,w}), (u,u|w,{u,w})]
        else:
            triples += [(u,y|z|u,{y,z,u})]
        x = u
    d = k+2
    active = {v for v,_,_ in triples}
    assert all(v.bit_count()==d for v in active)
    assert len(active)==len(triples)==len({r for _,r,_ in triples})
    val = {}
    for j,(v,r,target) in enumerate(triples):
        assert r < 1 << (m+13)
        # Test literal subset inclusion using every d-subset of this row.
        support = {s for s in rsubsets(r,d) if s in active}
        assert support == target and v in support,(m,k,j,support-target)
        val[v] = int(j==0) - sum(val[s] for s in support if s!=v)
    assert val[x] == (-1)**sum(isd for _,isd in edges) * (1<<(len(V)-1))
    counts["vertices"] += len(V)
    counts["active rows"] += len(triples)
    return triples

def full(m,k,triples):
    # Build every row and column of the completed interpolation matrix.
    n,d=m+13,k+2
    active = {v for v,_,_ in triples}
    inactive = [s for q in range(d+1) for s in rsubsets((1<<n)-1,q) if s not in active]
    rows = inactive+[r for _,r,_ in triples]
    cols = inactive+[v for v,_,_ in triples]
    N = sum(comb(n,j) for j in range(d+1))
    assert len(set(rows))==len(set(cols))==N
    at = {s:j for j,s in enumerate(cols)}
    sparse = [[at[t] for t in allsubsets(r) if t in at] for r in rows]
    assert all(max(v)==j for j,v in enumerate(sparse))
    # Back substitution for the last row of the inverse.
    q = [0]*(N-1)+[1]
    for j in reversed(range(N)):
        for t in sparse[j]:
            if t!=j:
                q[t] -= q[j]
    start = len(inactive)
    assert abs(q[start]) == 1<<(comb(m,k)-1)
    if q[start] < 0:
        q = [-z for z in q]
    for exact in [False,True]:
        b = [int(j==start) if exact else 1 if q[j]>=0 else -1 for j in range(N)]
        c = []
        for j,s in enumerate(sparse):
            c.append(b[j]-sum(c[t] for t in s if t!=j))
        assert abs(c[-1]) == (q[start] if exact else sum(map(abs,q)))
        # Evaluate on the entire cube by the subset zeta transform.
        f = [0]*(1<<n)
        for t,w in zip(cols,c):
            f[t] = w
        for i in range(n):
            mask = 1<<i
            for t in range(1<<n):
                if t&mask:
                    f[t] += f[t^mask]
        assert [f[t] for t in rows] == b
    print("full",n,d,N,"rows; absolute inverse witness",q[start])

if __name__=="__main__":
    counts=Counter()
    for m in range(2,15):
        for k in range(1,m):
            t=construct(m,k,counts)
            if (m,k) in [(2,1),(3,1),(4,2),(5,2),(6,3)]:
                full(m,k,t)
    print(dict(counts))
