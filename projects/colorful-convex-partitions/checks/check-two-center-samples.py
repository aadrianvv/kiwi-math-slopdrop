"""Exact check of three weighted-center samples, not of a fixed two-cloud input."""
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
ALL = (1 << 16) - 1
COLORS = (63, 31 << 6, 31 << 11)

def minus(p, q):
    return tuple(a-b for a,b in zip(p,q))

def dot(p,q):
    return sum(a*b for a,b in zip(p,q))

def cross(u,v):
    return (u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0])

def feasible_masks(a):
    rows = (HERE / f'two-centers-{a}.txt').read_text().splitlines()
    X = [tuple(Fraction(t) for t in s.split()) for s in rows]
    assert len(X)==18 and all(len(p)==3 for p in X)
    denom = lcm(*(q.denominator for p in X for q in p))
    X = [tuple(int(q*denom) for q in p) for p in X]
    masks = set()
    for i,j,k in combinations(range(18),3):
        normal = cross(minus(X[j],X[i]), minus(X[k],X[i]))
        offset = dot(normal,X[i])
        boundary = (1<<i)|(1<<j)|(1<<k)
        strict = 0
        for z in range(18):
            if (boundary>>z)&1:
                continue
            v = dot(normal,X[z])-offset
            assert v, (i,j,k,z)
            if v>0:
                strict |= 1<<z
        min_weight = a*((strict>>16)&1)+(8-a)*((strict>>17)&1)
        max_weight = min_weight+a*((boundary>>16)&1)+(8-a)*((boundary>>17)&1)
        optional = boundary&ALL
        u = optional
        while True:
            mask = (strict&ALL)|u
            m = mask.bit_count()
            q = m//2
            if (m%2==0 and 1<=q<=7 and min_weight<=q<=max_weight
                and all((mask&c).bit_count()<=q and ((ALL^mask)&c).bit_count()<=8-q for c in COLORS)):
                masks.add(min(mask,ALL^mask))
            if not u:
                break
            u = (u-1)&optional
    return masks

for a in (2,3,4):
    masks = feasible_masks(a)
    assert len(masks)==8, (a,masks)
    print(f'{a}+{8-a}: {len(masks)} exact admissible minor-side masks:', sorted(masks))
