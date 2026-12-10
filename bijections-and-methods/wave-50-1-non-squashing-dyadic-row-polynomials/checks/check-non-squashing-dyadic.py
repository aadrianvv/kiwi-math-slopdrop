#!/usr/bin/env python3
from collections import Counter

def rows(n, base):
    r = [(1,)]
    for j in range(1, n+1):
        a,b = list(r[-1]),r[j//base]
        a += [0]*max(0,len(b)+1-len(a))
        for i,v in enumerate(b):
            a[i+1] += v
        r.append(tuple(a))
    return r

def check(n, base):
    r=rows(n,base)
    for j in range(1,n+1):
        p=1
        while p*base<=j: p*=base
        d=j//p
        m=j-d*p
        a=[0]*len(r[j])
        for k,t in enumerate(r[m]):
            for i,v in enumerate(r[d*(p//base**k)]):
                a[i+k]+=t*v
        assert tuple(a)==r[j], (j,base)
    return r

r=check(16383,2)
for b in (3,4,5,7):
    check(4096,b)
M=[(1,)]
for j in range(1,14):
    M.append((1,)+tuple(sum(M[j-1][i]*M[i][k-1] for i in range(k-1,j)) for k in range(1,j+1)))
    assert M[j]==r[2**(j-1)][::-1]

def lists(left,total):
    yield 0
    for v in range(max(1,total),left+1):
        for k in lists(left-v,total+v):
            yield k+1

for n in range(1,41):
    c=Counter(lists(n,0))
    assert tuple(c[i] for i in range(len(r[n])))==r[n]
print("PASS: 16,383 binary + 16,384 nonbinary entire blocks/rows; 13 matrix anchors; 40 direct cumulative partition rows")
