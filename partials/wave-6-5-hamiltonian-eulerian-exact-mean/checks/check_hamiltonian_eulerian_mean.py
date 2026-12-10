from itertools import permutations
from collections import Counter
from fractions import Fraction
from math import comb, factorial
for n in range(3,8):
    P=Counter()
    for q in permutations(range(1,n)):
        order=(0,)+q
        succ=[order[(order.index(i)+1)%n] for i in range(n)]
        for b in range(1<<n):
            v=[0]*n
            for i in range(n):v[succ[i] if b>>i&1 else i]+=1
            P[tuple(v)]+=(-1)**b.bit_count()
    expected=Fraction(sum(c*P[tuple(2-x for x in v)] for v,c in P.items()),
                      factorial(n-1)**2)
    if n%2==0:
        s=n//2
        claimed=4+Fraction(4,comb(2*s,s))*sum(comb(2*j,j) for j in range(s))
    else:claimed=0
    assert expected==claimed
    print(f"n={n}: exact signed mean {expected}")
