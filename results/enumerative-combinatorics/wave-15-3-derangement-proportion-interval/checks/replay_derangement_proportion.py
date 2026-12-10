from itertools import permutations
from functools import lru_cache
from fractions import Fraction

def op(a,b): return a+tuple(x+len(a) for x in b)
def sk(a,b): return tuple(x+len(b) for x in a)+b
def der(a): return all(x!=i for i,x in enumerate(a))
def first(a):
    for j in range(1,len(a)+1):
        if max(a[:j])==j-1:return j
    return 0
@lru_cache(None)
def layer(n):
    if n==0:return [()]
    if n==1:return [(0,)]
    return [op((0,),x) for x in layer(n-1)]+[op((1,0),x) for x in layer(n-2)]

small=[list(permutations(range(j))) for j in range(7)]
checks=0
for n in range(10,17):
    for q in range(2,5):
        suffixes=[p for j in range(q+1) for p in small[j]]
        for k in range(2,4):
            C={sk(a,b) for j in range(k+1) for b in small[j] for a in layer(n-len(b))}
            N={op(a,b) for b in suffixes for a in layer(n-len(b))}
            expected_total=sum(len(small[j])*len(layer(n-j)) for j in range(k+1))
            expected_add=sum(sum(first(b)>2 for b in small[j])*len(layer(n-j)) for j in range(q+1))
            expected_d=sum(len(small[j])*len(layer(n-j)) for j in range(2,k+1))
            expected_d+=int(n%2==0)+1  # k=0 only grids of 21; k=1 only all singletons
            assert len(C)==expected_total
            assert len(C|N)==expected_total+expected_add
            assert sum(map(der,C))==expected_d
            assert C&N==set(layer(n))
            checks+=1
r=Fraction(1,10)
D=120
for i in range(101):
    x=Fraction(D*i,100)/(1-r)
    rem=x
    s=0
    for j in range(32):
        d=min(D,rem.numerator//rem.denominator)
        rem=(rem-d)/r
        assert 0<=rem<=D/(1-r)
        s+=d*r**j
    assert 0<=x-s<=D*r**32/(1-r)
print(f'{checks} exhaustive finite transfer/mixing tests and 101 digit replays passed')
