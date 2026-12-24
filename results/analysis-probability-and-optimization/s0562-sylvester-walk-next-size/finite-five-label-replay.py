from collections import Counter
from functools import cmp_to_key

def cuts(word, m=5):
    out = []
    for mask in range(2, 1 << m, 2):  # anchor zero on the zero side
        b = [((mask >> u) ^ (mask >> v)) & 1 for u, v in word]
        if sum(x != y for x, y in zip(b, b[1:] + b[:1])) == 2:
            out.append(mask)
    return out

def words(order, history=()):
    if len(history) == 10:
        yield history
    for i in range(4):
        u, v = order[i:i+2]
        if u < v:
            yield from words(order[:i] + (v, u) + order[i+2:],
                             history + ((u, v),))

tally, zeros = Counter(), set()
for w in words(tuple(range(5))):
    r = len(cuts(w))
    tally[r] += 1
    if r == 0:
        zeros.add(w)
assert tally == {0: 8, 1: 400, 2: 360}

def shift(w):
    u, v = w[0]
    T = {u: v, v: u}
    return tuple(tuple(sorted((T.get(i, i), T.get(j, j))))
                 for i, j in w[1:] + w[:1])

rep = tuple(tuple(map(int,p)) for p in
            "01 02 34 04 12 14 03 13 24 23".split())
orbit = set()
for w in (rep, tuple((4-j, 4-i) for i, j in rep[::-1])):
    while w not in orbit:
        orbit.add(w)
        w = shift(w)
assert orbit == zeros

pts = [(12,5),(10,0),(8,6),(5,8),(11,7)]
a = []
for i, (xi,yi) in enumerate(pts):
    for j, (xj,yj) in enumerate(pts[i+1:], i+1):
        x,y = xj-xi, yj-yi
        if y < 0 or (y == 0 and x < 0):
            x,y = -x,-y
        a.append((i,j,x,y))
def cmp(A,B):
    c = A[3]*B[2] - A[2]*B[3]
    return (c > 0) - (c < 0)
a.sort(key=cmp_to_key(cmp))
assert all(cmp(x,y) == -1 for x,y in zip(a,a[1:]))
assert cuts(tuple((i,j) for i,j,x,y in a)) == [14]

