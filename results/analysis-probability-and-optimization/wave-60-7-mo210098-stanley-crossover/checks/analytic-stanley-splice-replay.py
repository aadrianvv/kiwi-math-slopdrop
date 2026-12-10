#!/usr/bin/env python3
"""Exhaustive exact regression for the mathematical splice lemma."""
from itertools import permutations
import sys

def H(x, m):
    if not x:
        return 0
    q=2*m
    a = [[0]+[-1]*(q-1) for _ in x]
    for i, v in enumerate(x):
        for j in range(i):
            asc=x[j]<v
            for r, k in enumerate(a[j]):
                if k>=0 and asc==(r<m):
                    t=(r+1)%q
                    a[i][t]=max(a[i][t], k+1)
    return max(a_i[0] for a_i in a)//q

def naive(x,m):
    r=0
    for b in range(1,1<<len(x)):
        y=[v for i,v in enumerate(x) if (b>>i)&1]
        if all((u<v)==((i//m)%2==0) for i,(u,v) in enumerate(zip(y,y[1:]))):
            r=max(r,(len(y)-1)//(2*m))
    return r

num=0
for n in range(1, int(sys.argv[1] if len(sys.argv)>1 else 7)+1):
    for x in permutations(range(n)):
        for m in range(1,5):
            h=H(x,m)
            if n<=5:
                assert h==naive(x,m)
            for s in range(n+1):
                q=H(x[:s],m)+H(x[s:],m)
                assert q<=h<=q+1, (x,m,s,h,q)
                num+=1
print(f"Verified {num} exact splice inequalities.")
