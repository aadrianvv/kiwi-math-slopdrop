"""Finite exact checks for hafnian residual formulas."""
from random import Random
from itertools import combinations as choose
from functools import reduce,cache
from operator import xor
rng=Random(565129)
def dot(a,b):return (a&b).bit_count()%2
def bits(S):
    while S:
        yield S&-S
        S&=S-1
def inv(rows):
    n=len(rows)
    A=[x | 1<<(i+n) for i,x in enumerate(rows)]
    for i in range(n):
        k=next((k for k in range(i,n) if A[k]>>i&1),None)
        if k is None:return
        A[i],A[k]=A[k],A[i]
        for j in range(n):
            if j!=i and A[j]>>i&1:A[j]^=A[i]
    return [sum((A[j]>>(n+i)&1)<<j for j in range(n)) for i in range(n)]
def check(n,d):
    while True:
        rows=[rng.getrandbits(n) for _ in range(n)]
        dual=inv(rows)
        if dual:break
    m=n-d
    L,V=rows[:m],dual[m:]
    def act(a):return reduce(xor,(L[i^1] for i in range(m) if dot(a,L[i])),0)
    A=[act(1<<j) for j in range(n)]
    @cache
    def haf(S):
        if not S:return 1
        e=S&-S
        return sum(haf(S^e^f) for f in bits(A[e.bit_length()-1]&S))
    P=haf((1<<n)-1)
    D=frozenset(range(d))
    def y(i,j):return act(V[i]&V[j])
    def four(T):
        a,b,c,e=T
        return dot(V[a]&V[b],y(c,e))^dot(V[a]&V[c],y(b,e))^dot(V[a]&V[e],y(b,c))
    @cache
    def F(S):
        if not S:return 1
        a=min(S)
        return sum(four((a,)+T)*F(S-{a}-set(T)) for T in choose(S-{a},3))%2
    def triple(T):
        i,j,k=T
        return (V[i]&y(j,k))^(V[j]&y(i,k))^(V[k]&y(i,j))
    def pair(x,z):return sum(dot(x,dual[i])*dot(z,dual[i^1]) for i in range(m))%2
    scale=1<<((d+3)//4)
    assert P%scale==0
    if d%4==0:answer=F(D)
    else:
        if any(F(D-set(t)) for t in choose(D,2)):return 0
        answer=0
        triples=list(map(frozenset,choose(D,3)))
        for I,J in choose(triples,2):
            if not I&J:answer^=F(D-I-J)*pair(triple(I),triple(J))
    assert P//scale%2==answer,(n,d,P,answer)
    return 1
if __name__=='__main__':
    for n,d in [(10,4),(12,4),(12,8),(10,6),(12,6),(14,10),(16,10),(16,12)]:
        print(n,d,sum(check(n,d) for _ in range(500)),flush=True)
