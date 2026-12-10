"""Exact lower-bound certificate for the 3-dimensional 18-vertex polytope."""
from itertools import combinations, product
V={(-1,-1,1),(-1,0,0),(-1,0,1),(-1,1,0),(0,-1,0),(0,-1,1),
   (0,0,-1),(0,1,-1),(0,1,1),(0,2,0),(1,-1,0),(1,0,-1),(1,0,1),
   (1,1,-1),(1,1,1),(1,2,0),(2,0,0),(2,1,0)}
X={(0,0,0),(1,0,0),(0,1,0),(1,1,0),(0,0,1)}
def sub(v,w):return tuple(a-b for a,b in zip(v,w))
def dot(v,w):return sum(a*b for a,b in zip(v,w))
def cross(v,w):
    return tuple(v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3] for i in range(3))
assert any(dot(sub(d,a),cross(sub(b,a),sub(c,a))) for a,b,c,d in combinations(V,4))
F=set()
for a,b,c in combinations(sorted(V),3):
    n=cross(sub(b,a),sub(c,a))
    if n==(0,0,0): continue
    h=dot(n,a)
    D={dot(n,v)-h for v in V}
    if max(D)<=0: F.add((n,h))
    elif min(D)>=0: F.add((tuple(-x for x in n),-h))
bbox=list(product(*(range(min(u[i] for u in V),max(u[i] for u in V)+1) for i in range(3))))
assert {v for v in bbox if all(dot(n,v)<=h for n,h in F)} == V | X
for v in V:
    normals=[n for n,h in F if dot(n,v)==h]
    witness=tuple(sum(n[i] for n in normals) for i in range(3))
    assert all(dot(witness,v)>dot(witness,u) for u in V-{v})
print(f"{len(bbox)} integer positions checked: {len(V)} exposed vertices and {len(X)} nonvertices")
