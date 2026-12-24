"""Optional exact S6 replay, using Billey--Warrington's mask formula."""
from itertools import combinations, product
from math import prod

n = 6
unit = 10**9
X = {(1, 1): 5*unit, (5, 5): 5*unit,
     (2, 2): 11*unit//10, (3, 3): 101*unit//100}
pairs = list(product(range(1, n), repeat=2))

# Every integer entry below is the specified rational entry times unit**25.
def entry(a, b):
    def inside(i, j):
        if i <= j:
            return a <= i and b <= n-j
        return a > i and b > n-j
    return prod(X.get((i, j), unit+1) if inside(i, j) else unit
                for i, j in pairs)


A = [[entry(a, b) for b in range(1, n+1)] for a in range(1, n+1)]
assert all(x > 0 for row in A for x in row)
ij = list(combinations(range(n), 2))
assert all(A[i][j]*A[k][l] > A[i][l]*A[k][j]
           for (i, k), (j, l) in product(ij, repeat=2))

rw = (3, 2, 1, 4, 3, 2, 5, 4, 3)
total = 0
seen = set()
for mask in product((0, 1), repeat=len(rw)):
    x = list(range(1, n+1))
    for b, i in zip(mask, rw):
        if b:
            x[i-1], x[i] = x[i], x[i-1]
    seen.add(tuple(x))
    # The actual column is n+1-x in one-based numbering.
    total += (-1)**(len(rw)-sum(mask))*prod(A[i][n-j] for i, j in enumerate(x))
assert x == [4, 5, 6, 1, 2, 3]
assert len(seen) == 230
den = unit**(len(pairs)*n)
assert -6259749013*den < total*10**12 < -6259749012*den
print("Strict minors: 36 + 225. Masks: 512. Products: 230.")
print("-0.006259749013 < immanant < -0.006259749012")
