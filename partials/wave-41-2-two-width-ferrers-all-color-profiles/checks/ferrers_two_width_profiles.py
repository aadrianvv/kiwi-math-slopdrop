#!/usr/bin/env python3
"""Independent small-board test of the two-width profile theorem; not proof by enumeration."""
from itertools import product,accumulate
def prefixes(B,C,D,E):
    # Explicit all vertex cuts, independently of threshold rectangle formulas.
    row=(C+E,)*B+(C,)*D
    v=[]
    for k in range(max(B+D,C+E)+1):
        m=B+D;n=C+E
        v.append(min(k*(a.bit_count()+b.bit_count())+
              sum((((1<<s)-1)&~b).bit_count() for i,s in enumerate(row) if not (a>>i)&1)
              for a in range(1<<m) for b in range(1<<n)))
    return v
def parts(n,k=None):
    if n==0:yield ();return
    if k is None:k=n
    for a in range(min(n,k),0,-1):
        for q in parts(n-a,a):yield (a,*q)
def profiles(B,C,D,E):
    row=(C+E,)*B+(C,)*D
    cells=[(i,j) for i,s in enumerate(row) for j in range(s)]
    A=[0]*len(row); H=[0]*(C+E);T=len(cells)
    sizes=[0]*T;result=set()
    def f(i,k):
        if i==T:
            result.add(tuple(sorted(sizes[:k],reverse=True)));return
        x,y=cells[i]
        options=((1<<(k+1))-1)&~(A[x]|H[y])
        while options:
            p=options&-options;options^=p;j=p.bit_length()-1
            A[x]^=p;H[y]^=p;sizes[j]+=1
            f(i+1,max(k,j+1))
            A[x]^=p;H[y]^=p;sizes[j]-=1
    f(0,0)
    return result
ns=0
for B,C,D,E in product(range(1,4),repeat=4):
    T=B*C+B*E+D*C
    if T>12:continue
    f=prefixes(B,C,D,E)
    F=lambda k:f[k] if k<len(f) else T
    exp={q for q in parts(T) if all(s<=F(k) for k,s in enumerate(accumulate(q),1))}
    R=profiles(B,C,D,E)
    assert exp==R,(B,C,D,E,exp-R,R-exp)
    ns+=len(R)
print('direct enumeration confirms',ns,'color profiles on all tested boards with area≤12')
