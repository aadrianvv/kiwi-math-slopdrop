#!/usr/bin/env python3
from fractions import Fraction
from itertools import permutations, combinations
from functools import lru_cache
from math import comb, factorial

def graph(S,M,m,L=0):
    n=len(S)+1; G=[0]*(n+M*m+L)
    def edge(a,b):
        G[a]|=1<<b;G[b]|=1<<a
    for a,b in combinations(range(n),2):edge(a,b)
    for i,T in enumerate(S,1):
        for v in T:
            for j in range(m):edge(i,n+v*m+j)
    for j in range(L):edge(0,n+M*m+j)
    return G

def count(G,root):
    N=len(G)
    @lru_cache(None)
    def suffix(s):
        if s==(1<<N)-1:return 1
        return sum(suffix(s|(1<<i)) for i,g in enumerate(G) if not (s>>i&1) and g&s)
    return suffix(1) if root else sum(suffix(1<<i) for i in range(N))

def prob(S,M,m):
    ans=Fraction(0)
    for p in permutations(S):
        missing=set(range(M))
        W=1
        for i,T in enumerate(p):
            W*=len(S)-i+m*len(missing)
            missing-=T
        ans+=Fraction(1,W)
    return ans

for S,M in [([{0,1,2},{3,4,5},{0,1,3},{2,4,5}],6),([{0,1,2},{0,3,4},{0,1,5}],6)]:
    N=len(S)
    for m in range(3):
        F=count(graph(S,M,m),True)
        assert Fraction(F,factorial(N+m*M))==prob(S,M,m)
    lead=Fraction(0)
    exact=sum(len(set.union(*T))==M for T in combinations(S,M//3))
    for p in permutations(S):
        missing=set(range(M));v=1;j=0
        for i,T in enumerate(p):
            v*=len(missing) or (N-i)
            j+=bool(missing)
            missing-=T
        if j==M//3:lead+=Fraction(1,v)
    assert lead==Fraction(exact,3**(M//3))

# Independent root-extraction check using finite differences.
S=[{0,1,2},{3,4,5},{0,1,3}]
H=graph(S,6,1);N=len(H)
vals=[Fraction(count(graph(S,6,1,L),False),factorial(L)) for L in range(N)]
fd=sum((-1)**(N-1-k)*comb(N-1,k)*v for k,v in enumerate(vals))
assert fd==2*count(H,True)
print("root extraction by finite differences, exact-cover leading coefficients (including zero), and rooted counts at m=0,1,2 all pass")
