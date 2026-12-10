from fractions import Fraction
from itertools import permutations, product, combinations

checks=small=0
for n in range(3,101):
    m=(n-1)//2
    d=2*((m-1)//4)
    H=lambda a,b: 0<min((a-b)%n,(b-a)%n)<=d//2
    for a,b in combinations(range(n),2):
        x=sum(H(a,c)+H(b,c) for c in range(n) if c not in (a,b))
        assert x <= m-1
        checks+=1
        if n<=12:
            R=[c for c in range(n) if c not in (a,b)]
            # Direct bipartite maximum matching, independently of the size bound.
            used={}
            def aug(c,seen):
                for e in R:
                    if e in seen or not (H(a,c) or H(b,e)): continue
                    seen.add(e)
                    if e not in used or aug(used[e],seen):
                        used[e]=c
                        return True
                return False
            assert sum(aug(c,set()) for c in R)<m
            small+=1
for n in range(2,70):
    h=n//2
    for i in range(h+1):
        for j in range(min(i,h-i)+1):
            s,t=Fraction(i,n),Fraction(j,n)
            z=Fraction(1,2)-s-t
            delta=z+s*t
            assert t<=4*delta and delta-z+t-2*s*t<=3*delta
for orientation in product((False,True),repeat=3):
    E={(a,b) if f else (b,a) for (a,b),f in zip(combinations(range(3),2),orientation)}
    assert any((a,b) in E and (b,c) in E for a,b,c in permutations(range(3)))
assert Fraction(1,16)<(Fraction(1,2)+Fraction(1,66))/8==Fraction(17,264)<Fraction(9,128)<Fraction(3,32)
print(f'{checks:,} star covers; {small} exact local matchings; scalar inequalities and all three-vertex tournaments verified.')
