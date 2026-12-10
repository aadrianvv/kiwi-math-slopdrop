from fractions import Fraction as Q
from itertools import product

k,x=31,17
assert x+Q(7*x*k,x*x-k)-Q(12*x,x*x-1)<k
k,x=37,23
hi,lo=Q(1473,1250),Q(1003,1000)
assert hi**2*(x*x-4*k)>x*x and lo**2*(x*x-4)<x*x
assert x+Q(7*x,2)*(hi-1)-6*x*(lo-1)<k

seen=0
for w in product(range(6),repeat=4):
    if any(a==b or a//2!=b//2 for a,b in zip(w,w[1:])):
        continue
    assert w[:2]==w[2:]
    seen+=1
assert seen==6
print("Both exact alphabet bounds verified; all six length-four continuations violate a loop.")
