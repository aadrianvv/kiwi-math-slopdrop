"""Independent exact-arithmetic replay for the nine-line dodecahedron."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json

data=json.loads((Path(__file__).parent/'certificates/dodecahedron-nine-lines.json').read_text())
P=[tuple(map(F,p)) for p in data['coordinates']]
L=[tuple(map(F,l)) for l in data['lines']]
canon=lambda i,j: tuple(sorted((i,j)))
E=sorted({canon(i,(i+1)%10) for i in range(10)}
         |{(i,i+10) for i in range(10)}
         |{canon(i+10,10+(i+2)%10) for i in range(10)})
assert len(E)==30 and len(P)==len(set(P))==20 and len(L)==len(set(L))==9
assert all(sum(i in e for e in E)==3 for i in range(20))
def orient(a,b,c):
    x,y=P[a];u,v=P[b];s,t=P[c]
    return (u-x)*(t-y)-(v-y)*(s-x)
def on(a,b,c):
    return not orient(a,b,c) and all(min(x,y)<=z<=max(x,y) for x,y,z in zip(P[a],P[b],P[c]))
def value(l,p):
    return l[0]*p[0]+l[1]*p[1]+l[2]
coverage=[0]*9
for a,b in E:
    cover=[i for i,l in enumerate(L) if not value(l,P[a]) and not value(l,P[b])]
    assert len(cover)==1,(a,b,cover)
    coverage[cover[0]]+=1
    assert all(not on(a,b,c) for c in range(20) if c not in (a,b))
for (a,b),(c,d) in combinations(E,2):
    if len({a,b,c,d})<4:continue
    assert not (orient(a,b,c)*orient(a,b,d)<0 and orient(c,d,a)*orient(c,d,b)<0)
    assert not any((on(a,b,c),on(a,b,d),on(c,d,a),on(c,d,b)))
assert all(coverage)
print('Dodecahedron G(10,2): all 30 edges on nine lines;',coverage)
print('All 540 edge–other-vertex and 375 disjoint-edge intersection tests passed.')
