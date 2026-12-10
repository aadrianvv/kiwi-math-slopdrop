#!/usr/bin/env python3
from bisect import bisect_left
from itertools import product
from math import lcm

def lis(p):
    t=[]
    for x in p:
        i=bisect_left(t,x)
        if i==len(t): t.append(x)
        else:t[i]=x
    return len(t)

def order(p):
    seen=set();o=1
    for i in range(len(p)):
        k=0
        while i not in seen:
            seen.add(i);i=p[i];k+=1
        if k:o=lcm(o,k)
    return o

def lift(k,seed,q):
    if k==q:return seed
    w=(q,k-q)
    pts=[(a,b,c,i,j,h) for a,b,c in product(range(2),repeat=3)
         for i in range(w[a]) for j in range(w[1-b]) for h in range(w[c])]
    assert pts==sorted(pts) and len(pts)==k**3
    I={x:i for i,x in enumerate(pts)}
    P=[]
    for a,b,c,i,j,h in pts:
        if (a,b,c)==(0,1,0):
            Q=seed[(i*q+j)*q+h]
            I0,J0,H0=Q//(q*q),Q//q%q,Q%q
            im=(a,b,c,I0,J0,H0)
        else:im=(c,1-a,1-b,h,w[a]-1-i,w[1-b]-1-j)
        P.append(I[im])
    assert sorted(P)==list(range(k**3))
    return P

if __name__=='__main__':
    seed=[int(x)-1 for x in '53827614']
    for k in range(2,27):
        p=lift(k,seed,2)
        assert lis(p)==lis([p[x] for x in p])==k
        assert order(p)==12
    print('Exact order 12 and both LIS lengths k verified for every 2 <= k <= 26.')
