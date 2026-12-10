#!/usr/bin/env python3
from collections import Counter
from itertools import product
from math import prod

def sat(clause,u):
    return any(bool(u>>(abs(v)-1)&1)==(v>0) for v in clause)

def local(clause,h,y):
    V=tuple(sorted(set(map(abs,clause))))
    K=1<<len(V)
    z=[]
    for b in range(K):
        coeff=sum(sat(clause,sum((1<<(v-1)) for i,v in enumerate(V) if a>>i&1))*(-1)**((a&b).bit_count()%2)
                  for a in range(K))
        p=sum((1<<(v-1)) for i,v in enumerate(V) if b>>i&1)
        z += [y|p|(h if coeff<0 else 0)]*abs(coeff)
    return z

def make(F,G,n,m):
    z=n+m+1
    H=[(z,)+C for C in F]
    H += [(-z,)+tuple((abs(v)+n)*(1 if v>0 else -1) for v in C) for C in G]
    H += [(z,-i) for i in range(n+1,n+m+1)]
    H += [(-z,-i) for i in range(1,n+1)]
    V=z+len(H); h=1<<V
    cols=[h]
    for i in range(V):cols += [1<<i,h|1<<i]
    R=V+1;S=1<<(z-1)
    for j,C in enumerate(H):
        y=1<<(z+j)
        S |= y
        cols+=local(C,h,y)
    def run(last):
        w=lambda u:sum((u&c).bit_count()%2 for c in cols+[last])
        return Counter(w(u) for u in range(1<<(V+1)))
    W0,W1=run(S),run(S|h)
    gap=sum(all(sat(C,x) for C in F) for x in range(1<<n))-sum(all(sat(C,x) for C in G) for x in range(1<<m))
    expected={R+sum(2**(len(C)-1)-1 for C in H):gap}
    for D in [1]+[2**len(C) for C in H]:
        zc=expected.copy()
        for j,b in expected.items():zc[j+D]=zc.get(j+D,0)-b
        expected=zc
    assert all(W0[i]-W1[i]==expected.get(i,0) for i in W0.keys()|W1.keys()|expected.keys())
    assert (W0==W1)==(gap==0)

for k in range(1,5):
    h=1<<k;y=2<<k
    for signs in product((-1,1),repeat=k):
        C=tuple((j+1)*sgn for j,sgn in enumerate(signs))
        cols=local(C,h,y)
        for a in range(1<<k):
            w=lambda z:sum((z&c).bit_count()%2 for c in cols)
            assert w(a|h|y)-w(a|h)==(1<<k)*sat(C,a)
for F,G,n,m in [
    ([(1,)],[(1,),(2,)],2,2),
    ([(1,2)],[(1,-2)],2,2),
    ([(1,),(-1,)],[(1,),(-1,)],1,1),
    ([(1,2,3)],[(1,)],3,1),
]:
    make(F,G,n,m)
print("all 340 local assignments and four complete polynomial-gap examples pass")
