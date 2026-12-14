"""Every marked pair fails: exact replay by minors and row reduction."""
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import prod

P = [
 [2,0,0,0,0], [0,2,0,0,0], [-2,-2,0,0,0],
 [1,1,-1,2,1], [-1,0,-2,-3,1], [0,-1,3,1,1],
 [0,1,1,1,2], [-1,-1,-1,0,2], [1,0,0,-1,2],
 [-1,1,2,-2,-2], [-1,-2,2,4,-2], [2,1,-4,-2,-2]]
V = range(12)
A = [[1]+p for p in P]


def null(rows):
    """Return a row basis for the right kernel over the rationals."""
    M = [list(map(Q, row)) for row in rows]
    m, n = len(M), len(M[0])
    pivots = []
    for j in range(n):
        r = len(pivots)
        i = next((i for i in range(r, m) if M[i][j]), None)
        if i is None:
            continue
        M[r], M[i] = M[i], M[r]
        M[r] = [u/M[r][j] for u in M[r]]
        for t in range(m):
            if t != r and M[t][j]:
                M[t] = [a-M[t][j]*b for a,b in zip(M[t], M[r])]
        pivots.append(j)
    out = []
    for j in range(n):
        if j not in pivots:
            x = [Q(0)]*n
            x[j] = Q(1)
            for i, u in enumerate(pivots):
                x[u] = -M[i][j]
            out.append(x)
    return out


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


assert not null(A)
facets = []
for F in combinations(V, 5):
    t = null([A[i] for i in F])
    if len(t) == 1:
        levels = [dot(a,t[0]) for a in A]
        if min(levels) >= 0 or max(levels) <= 0:
            assert levels.count(0) == 5
            facets.append(F)
assert len(facets) == 60
assert all(set.intersection(*(set(F) for F in facets if v in F)) == {v} for v in V)


def faces(k):
    return {F for T in facets for F in combinations_with_replacement(T,k)}


assert all(t in faces(2) for t in combinations([0,1,2], 2))
G = (0,1,2)
faces3 = faces(3)
assert G not in faces3
Y = list(zip(*null(list(zip(*A)))))
assert len(Y[0]) == 6


def cubic(t):
    ans = {row: Q(0) for row in combinations_with_replacement(range(6),3)}
    for inds in product(range(6),repeat=3):
        ans[tuple(sorted(inds))] += prod(Y[u][j] for u,j in zip(t,inds))
    return list(ans.values())


H = [T for T in combinations_with_replacement(V,3) if T not in faces3 and T != G]
M = [cubic(T) for T in H]
kernel = null(M)
assert len(kernel) == 1 and len(M) == 91
coef = lambda T: dot(cubic(T), kernel[0])
assert coef(G)
print('facets:', len(facets), 'degree-three constraints:', (len(M),len(M[0])), 'kernel:', len(kernel))
for T in [(0,1,5),(1,2,3),(0,2,4)]:
    r = coef(T)/coef(G)
    print(T, r)
    assert T in faces3 and r == Q(28637820,9950231371)
