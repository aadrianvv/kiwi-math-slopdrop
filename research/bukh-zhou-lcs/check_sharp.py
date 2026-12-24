"""Ancillary finite checks for the sharp Bukh–Zhou construction."""
from bisect import bisect_left
from itertools import permutations, product
from random import Random

def lcs(a,b):
    pos={x:i for i,x in enumerate(b)}
    tails=[]
    for x in a:
        y=pos[x]
        j=bisect_left(tails,y)
        if j==len(tails): tails.append(y)
        else: tails[j]=y
    return len(tails)

def order(p,i,a,c):
    ar={x:r for r,x in enumerate(a)}
    cr={x:r for r,x in enumerate(c)}
    return sorted(product(range(p),repeat=3),key=lambda q:(ar[(i*i*q[0]+i*q[1]+q[2])%p],(2*i*q[0]+q[1])%p,cr[q[0]]))

p=3
ps=list(permutations(range(p)))
draws=[(i,a,c,order(p,i,a,c)) for i,a,c in product(range(p),ps,ps)]
for i,a,c,x in draws:
    for j,b,d,y in draws:
        z=lcs(x,y)
        if i==j: assert z==p*lcs(a,b)*lcs(c,d)
        else: assert z<=2*(2*p-1)
print(f'{len(draws)**2} exhaustive ordered draw pairs at p=3')
rng=Random(0)
for p in (5,7,11):
    for _ in range(160):
        i,j=(rng.randrange(p) for u in range(2))
        a,b,c,d=[rng.sample(range(p),p) for u in range(4)]
        z=lcs(order(p,i,a,c),order(p,j,b,d))
        if i==j: assert z==p*lcs(a,b)*lcs(c,d)
        else: assert z<=2*(2*p-1)
    print(f'160 seeded ordered draw pairs at p={p}')

