from fractions import Fraction
from itertools import permutations
from math import comb, exp, isqrt

for d,p,m in [(4,1,2), (5,1,4), (6,2,2), (7,2,2), (8,2,4)]:
    q=p*m
    hit=total=fsum=0
    for pi in permutations(range(d)):
        total+=1
        Z=[[0]*p for _ in range(p)]
        K=0
        for a,b in enumerate(pi[:q]):
            if b<q:
                K+=1
                Z[b//m][a//m]+=(-1)**((a%m>=m//2)+(b%m>=m//2))
        if K==1:
            hit+=1
            assert sum(x*x for row in Z for x in row)==1
        fsum+=sum(x*x for row in Z for x in row)
    formula=Fraction(q*q,d)*Fraction(comb(d-q,q-1),comb(d-1,q-1))
    assert Fraction(hit,total)==formula
    assert Fraction(fsum,total*m*m)==Fraction(p*p,d-1)
    print(f"d={d} p={p} m={m}: exact hit {formula}, second moment verified")
for d in range(64,161):
    for p in range(1,isqrt(d)//4+1):
        m=2*(isqrt(d)//(2*p)); q=p*m
        assert d<=4*q*q and q*q<=d
        prob=Fraction(q*q,d)*Fraction(comb(d-q,q-1),comb(d-1,q-1))
        assert prob>=exp(-4)/4
print("uniform overlap lower bound verified on d=64..160")
