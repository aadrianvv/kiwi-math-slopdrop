#!/usr/bin/env python3
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
DATA=json.loads(Path(__file__).with_name('torus_hole_witnesses.json').read_text())
for n,pts in DATA.items():
    n=int(n)
    assert len(set(map(tuple,pts)))==len(pts)==2*n+2
    for pf in (lambda x,y:x,lambda x,y:y,lambda x,y:(x+y)%n,lambda x,y:(x-y)%n):
        cnt=Counter(pf(x,y) for x,y in pts)
        assert all(cnt[r]>=2 for r in range(n))
    if n==6:
        print('6-torus marginals:', [tuple(Counter(pf(x,y) for x,y in pts)[r] for r in range(n))
            for pf in (lambda x,y:x,lambda x,y:y,lambda x,y:(x+y)%n,lambda x,y:(x-y)%n)])
for n in range(3,350,3):
    s=n*(n-1)*(2*n-1)//6
    assert (4*s)%n!=0
d=3
U=list(product(range(3),repeat=d))
index={x:i for i,x in enumerate(U)}
R=[(1<<len(U))-1 for _ in U]
for i,r in enumerate(R):R[i]=r^(1<<i)
for x,z in combinations(U,2):
    if any((a-b)%2 for a,b in zip(x,z)):continue
    y=tuple((a+b)//2 for a,b in zip(x,z))
    for a,b in combinations([index[x],index[y],index[z]],2):
        R[a]&=~(1<<b)
        R[b]&=~(1<<a)
def seek(P,k):
    if k==0:return ()
    while P.bit_count()>=k:
        q=P&-P
        i=q.bit_length()-1
        P^=q
        r=seek(P&R[i],k-1)
        if r is not None:return (i,)+r
    return None
assert seek((1<<len(U))-1,7) is None
q=seek((1<<len(U))-1,6)
assert q is not None
print('3-cube witness:',[U[i] for i in q])
print('PASS: five torus witnesses, congruence checks, exact size-six ternary 3-cube')
