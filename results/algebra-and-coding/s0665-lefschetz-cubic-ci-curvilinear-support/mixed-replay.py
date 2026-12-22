from itertools import combinations, permutations
from math import comb

def minor(n, B, b, c):
    W = {k: sum(comb(3,i)*comb(3-i,j)*b**j*c**i
                for i in range(4) for j in range(4-i) if 3*i+j == k)
         for k in range(n)}
    ans = 0
    for p in permutations(B):
        term = (-1)**sum(x > y for i,x in enumerate(p) for y in p[i+1:])
        for x,y in zip(B,p):
            term *= W.get(n-1-x-y, 0)
        ans += term
    return ans

assert minor(9, [0,1,2,3,4], 2,3) == 3475872
L = [minor(8, J, 2,3) for J in combinations([0,1,2,3,4,6], 4) if 0 in J]
assert L == [316764,72936,14958,3412,-1800,3025,1788,1512,1296,36]
assert minor(8, [0,1,2,3,4], 0,1) == 108
