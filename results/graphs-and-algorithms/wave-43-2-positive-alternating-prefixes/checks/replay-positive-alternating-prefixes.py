from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement

def original(a):
    ct=Counter(a)
    V=tuple(ct)
    @lru_cache(None)
    def f(c,x):
        if not any(c):
            return x==0
        for i,k in enumerate(c):
            if k and (V[i]-x>0 or (sum(c)==1 and V[i]-x==0)):
                d=c[:i]+(k-1,)+c[i+1:]
                if f(d,V[i]-x): return True
        return False
    return f(tuple(ct.values()),0)

def increment_walk(v,B):
    ct=Counter([3*a for a in v]+[-3*B]*(len(v)//3)+[1,3*B+1])
    V=tuple(ct)
    @lru_cache(None)
    def f(c,s):
        if not any(c): return s==3*B+2
        for i,k in enumerate(c):
            z=s+V[i]
            if k and (1<=z<=3*B+1 or (sum(c)==1 and z==3*B+2)):
                d=c[:i]+(k-1,)+c[i+1:]
                if f(d,z): return True
        return False
    return f(tuple(ct.values()),0)

def triples(v,B):
    if not v: return True
    for i in range(1,len(v)):
        for j in range(i+1,len(v)):
            if v[0]+v[i]+v[j]==B and triples(tuple(x for k,x in enumerate(v) if k not in (0,i,j)),B): return True
    return False

def reduction(v,B):
    m=4*(len(v)//3)+3
    K,q=4*m-1,3*B+1
    return [1,1]+[2*(K*q+4)]*m+[2*K*(q+d) for d in [3*a for a in v]+[-3*B]*(len(v)//3)+[1,3*B+1]]

n=ndirect=nno=0
for t in range(1,4):
    for B in range(6,24):
        for v in combinations_with_replacement(range(B//4+1,(B+1)//2),3*t):
            if sum(v)!=t*B: continue
            ans=triples(v,B)
            assert increment_walk(v,B)==ans,(B,v)
            n+=1
            nno+=not ans
            if t<=2 and B<=20:
                assert original(reduction(v,B))==ans,(B,v)
                ndirect+=1
assert nno>0
print(f'{n} 3-partition instances (including {nno} no-instances) matched the induced stock-walk test; {ndirect} also matched direct full-ordering search.')
