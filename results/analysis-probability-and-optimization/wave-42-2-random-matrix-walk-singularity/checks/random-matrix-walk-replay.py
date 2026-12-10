#!/usr/bin/env python3
from itertools import product, permutations
from collections import Counter
from fractions import Fraction

for a,b,c,d in product(range(6),repeat=4):
    S=a+b+c+d;X=a-b-c+d;R=a+b-c-d;C=a-b+c-d
    assert 4*(a*d-b*c)==S*X-R*C
for x in range(1,41):
    p=Fraction(x+1,2*x)
    assert p*(x+1)**2+(1-p)*(x-1)**2==x*x+3
    assert p/Fraction(x+1)+((1-p)/Fraction(x-1) if x>1 else 0)<=Fraction(1,x)

def count(n,L):
    P=tuple(permutations(range(n)))
    sig=[(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)) for p in P]
    def det(M):
        ans=0
        for p,s in zip(P,sig):
            f=s
            for i in range(n):f*=M[i*n+p[i]]
            ans+=f
        return ans
    H={tuple(int(i//n==i%n) for i in range(n*n)):1}
    counts=[1]
    for _ in range(L):
        J=Counter()
        for M,a in H.items():
            for i in range(n*n):
                Q=M[:i]+(M[i]+1,)+M[i+1:]
                if det(Q):J[Q]+=a
        H=J;counts.append(sum(H.values()))
    return counts
assert count(1,5)==[1]*6
for n,L in ((2,9),(3,5)):
    Z=count(n,L)
    assert Z[:3]==[1,n*n,n**4-n*(n-1)]
    assert all(b<=a*n*n for a,b in zip(Z,Z[1:]))
    print(n,Z)
print("determinant identity, tilted moment, and finite-horizon recurrences pass")
