#!/usr/bin/env python3
"""Finite stress tests for the two pathwise arguments, not proofs of the limits."""
from itertools import product, permutations, combinations
from bisect import bisect_right
from collections import deque

def run_gap(R=4, M=5, h=4):
    # Arbitrary nonnegative integer initial comparison masses of total <= M.
    # Arbitrary extra input and mark words, as long as comparison total <= M.
    # Marks at integer levels, including zero, exercise ties and exact resets.
    initial=[((R,)+(0,)*(h-1),y,(0,)*h)
             for y in product(range(M+1),repeat=h) if sum(y)<=M]
    queue=deque(initial)
    seen=set(initial)
    edges=0
    def push(t):
        nonlocal edges
        edges += 1
        if t not in seen:
            queue.append(t)
            seen.add(t)
    def mark(y,i,v):
        b=list(y)
        d=max(0,b[i]-v)
        b[i]-=d
        if i+1<h:
            b[i+1]+=d
        return tuple(b),d
    while queue:
        x,y,q=queue.popleft()
        for b in range(1,M-sum(y)+1):
            push((x,(y[0]+b,)+y[1:],q))
        for i in range(h):
            for v in range(max(x[i],y[i])):
                X,a=mark(x,i,v)
                Y,b=mark(y,i,v)
                u=list(q)
                assert a==b or (a-b)*((a>0)-(b>0))>=0
                if a>b:
                    assert u[i]!=2,(x,y,q,i,v)
                    u[i]=1
                elif a<b and u[i]==1:
                    u[i]=2
                push((X,Y,tuple(u)))
    print("Sign automata, reached states and transitions:",len(seen),edges)

def test_gadget():
    # Tops A=100, B=200; pile i is the third. When i is absent the
    # label ceiling itself is B, so no outside mark above B is possible.
    # Test arbitrary interleavings of three exterior marks, for occupied
    # and empty i and i+1, with labels on both sides of the gap.
    cases=0
    for initial in [[60,100],[60,100,200],[60,100,200,215],
                    [60,100,200,215,260]]:
        for selected in combinations(range(8),5):
            for exterior in permutations([10,35,72,93] + ([207,231,275] if len(initial)>2 else []),3):
                result=[]
                for third in (132,167):
                    inside=iter((147,182,third,112,122))
                    outside=iter(exterior)
                    x=list(initial)
                    receipt=0
                    for t in range(8):
                        u=next(inside) if t in selected else next(outside)
                        j=bisect_right(x,u)
                        if j==len(x):
                            x.append(u)
                        else:
                            x[j]=u
                        receipt+=(j==2)
                    result.append((x,receipt))
                (l,a),(r,b)=result
                if l[1]!=100:
                    continue
                assert r[1]==100
                assert l==r and (a,b)==(3,2),(initial,selected,exterior,result)
                cases+=1
    print("Successful paired gadget tests:",cases)

if __name__=="__main__":
    run_gap()
    test_gadget()

