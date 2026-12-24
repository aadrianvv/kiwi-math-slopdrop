"""Exact replay of the nine-vertex missing-face sign-extension obstruction."""
from itertools import combinations, combinations_with_replacement, product
from math import prod

A = [(2, 2, 1), (1, -2, 2), (1, 0, 2), (-2, 1, 0), (-2, -1, -2),
     (1, 0, -2), (0, -1, -2), (-1, 2, 1), (0, -1, 0)]
V = set(range(9))
assert all(sum(col) == 0 for col in zip(*A))


def det(T):
    (a, b, c), (d, e, f), (g, h, i) = (A[j] for j in T)
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


assert [T for T in combinations(range(9), 3) if det(T) == 0] == [(1, 2, 8)]
assert A[1] == tuple(x + 2*y for x, y in zip(A[2], A[8]))
complements = []
for T in combinations(range(9), 4):
    w = [(-1)**i * det(T[:i] + T[i+1:]) for i in range(4)]
    if min(w) > 0 or max(w) < 0:
        complements.append(T)


def word(T):
    return ''.join(map(str, T))


print('positive supports:', len(complements), ' '.join(map(word, complements)))
assert len(complements) == 30


def missing(k):
    return [t for t in combinations(range(9), k)
            if all(set(t).intersection(F) for F in complements)]


assert not missing(2)
assert all(len(set.intersection(*(V - set(T) for T in complements if i not in T)))
           == 1 for i in V)
M = missing(3)
print('missing triples:', ' '.join(map(word, M)))
assert ' '.join(map(word, M)) == '012 025 027 037 056 057 128 237 347 456'
assert (2, 5, 6) not in M


def cubic(t):
    ans = {row: 0 for row in combinations_with_replacement(range(3), 3)}
    for ids in product(range(3), repeat=3):
        ans[tuple(sorted(ids))] += prod(A[u][b] for u, b in zip(t, ids))
    return list(ans.values())


rows = [cubic(t) for t in M]
c = [-13, 13, 20, 392, -1078, -28, -156, 776, 784, -1848]
lhs = [1308*v for v in cubic((2, 5, 6))]
rhs = [sum(u*v for u, v in zip(c, col)) for col in zip(*rows)]
assert lhs == rhs
print('both sides:', lhs)


def bareiss(rows):
    a = [v[:] for v in rows]
    n = len(a)
    prev, sign = 1, 1
    for i in range(n-1):
        if not a[i][i]:
            j = next(j for j in range(i+1, n) if a[j][i])
            a[i], a[j] = a[j], a[i]
            sign *= -1
        p = a[i][i]
        for j in range(i+1, n):
            for k in range(i+1, n):
                x = p*a[j][k] - a[j][i]*a[i][k]
                assert x % prev == 0
                a[j][k] = x // prev
        prev = p
    return sign*a[-1][-1]


assert bareiss(rows) == -22602240
print('missing cubic determinant:', bareiss(rows))
print('1308 lambda_256 = 13 lambda_025')
