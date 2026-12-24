"""Finite local verification for the 79-regular example in regular-seam.md.

Run python3 check_regular.py with NumPy and SciPy installed.
The assignment solver is used only to propose permutations. Every certificate
is checked by integer arithmetic, with explicit vertex and edge data.
"""
from functools import lru_cache
import numpy as np
from scipy.optimize import linear_sum_assignment

D = 79
H = tuple(range(8))
S = (0, 1, 2, 4, 8, 16, 32, 56)
A3 = {15, 21, 26, 28, 31, 37, 39, 55}
A4 = A3 | {13, 14, 27, 30, 46, 51, 52, 59}
B = {d: tuple(sorted(set(range(1,64))-a))
     for d,a in [(2,set()), (3,A3), (4,A4)]}

def present(i,j):
    return (j == -1 and i <= 0) or (j >= 0 and i <= j+2)

@lru_cache(None)
def neighbors(p):
    i,j = p
    assert present(i,j)
    ne = {(x,y) for x,y in [(i+1,j),(i-1,j),(i,j+1),(i,j-1)] if present(x,y)}
    if p == (0,-1):
        ne.add((1,0))
    if p == (1,0):
        ne.add((0,-1))
    return sorted(ne)

def shifts(p,q):
    if p == q:
        return B[len(neighbors(p))]
    if p[0] != q[0] and p[1] != q[1]:
        return H
    if p[0] == q[0] and min(p[1],q[1]) == -1:
        return H
    if p[1] == q[1] and min(p[0],q[0]) == 0:
        return H
    return S

@lru_cache(None)
def star(x):
    p,h = x
    g = frozenset((q,h^k) for q in [p]+neighbors(p) for k in shifts(p,q))
    assert x not in g and len(g) == D
    return g

@lru_cache(None)
def dist3(x,y):
    if x == y:
        return 0
    if y in star(x):
        return 1
    return 3 if star(x).isdisjoint(star(y)) else 2

def certificate(x,y):
    assert x in star(y) and y in star(x)
    sources, targets = sorted(star(x)-{y}), sorted(star(y)-{x})
    cost = np.array([[dist3(a,b) for b in targets] for a in sources],dtype=np.int8)
    ii,jj = linear_sum_assignment(cost)
    assert sorted(ii) == sorted(jj) == list(range(D-1))
    total = sum(dist3(sources[i],targets[j]) for i,j in zip(ii,jj))
    assert total <= D+1, (x,y,total)
    return total

def representative(i,j):
    if i < -4:
        return (-4,min(j,11))
    if i <= 6:
        return (i,min(j,11))
    return (6,min(j-i+6,11))

def local_profile(p):
    i,j = p
    prof = []
    for dx in range(-3,4):
        for dy in range(-3,4):
            q = i+dx,j+dy
            if not present(*q):
                continue
            prof.append((dx,dy,len(neighbors(q)),tuple(
                (r[0]-q[0],r[1]-q[1],shifts(q,r))
                for r in neighbors(q)
                if max(abs(r[0]-i),abs(r[1]-j)) <= 3)))
    return tuple(prof)

if __name__ == '__main__':
    reps = [(i,j) for i in range(-4,7) for j in range(-1,12) if present(i,j)]
    profs = {local_profile(p):p for p in reps}
    for i in range(-20,21):
        for j in range(-1,31):
            if present(i,j):
                assert local_profile((i,j)) == local_profile(representative(i,j)), (i,j)
    counts, worst = 0, 0
    for p in profs.values():
        for q in neighbors(p):
            for h in shifts(p,q):
                worst = max(worst,certificate((p,0),(q,h)))
                counts += 1
        dist3.cache_clear()
    print(len(reps), 'representatives,', len(profs), 'profiles,',
          counts, 'certificates, largest cost', worst, 'of', D+1)
