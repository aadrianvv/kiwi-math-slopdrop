from itertools import combinations, product
from math import comb

def path_row(j):
    out = [0, 0, 0]
    for plus in range(j+1):
        for minus in range(j-plus+1):
            free = j-plus-minus
            a, b = 2*plus-j, j-2*minus
            ways = comb(j, plus)*comb(j-plus, minus)
            for i, t in enumerate((0, 1, j % 2)):
                if a < t < b or (i<2 and free==0 and a==t):
                    out[i] += ways
    return tuple(out)

assert [path_row(j) for j in range(2,11)] == [
    (3,3,1), (13,7,4), (27,39,21), (141,81,71),
    (303,423,283), (1429,939,904), (3307,4287,3237),
    (13981,10201,10075), (34383,41943,34131),
]

def component(n, edges):
    seen = {0}
    while True:
        other = seen | {v for u,v in edges if u in seen} | {u for u,v in edges if v in seen}
        if other == seen:
            return seen
        seen = other

def has_K4_minor(n, edges):
    e = {frozenset(ab) for ab in edges}
    def adjacent(A,B):
        return any(frozenset((u,v)) in e for u in A for v in B)
    for S in combinations(range(n),4):
        if all(frozenset(ab) in e for ab in combinations(S,2)):
            return True
    if n==5:
        for i,j in edges:
            parts = [[i,j]] + [[k] for k in range(n) if k not in (i,j)]
            if all(adjacent(A,B) for A,B in combinations(parts,2)):
                return True
    return False

def cardinality(n, edges):
    tree, seen = [], {0}
    while len(seen)<n:
        u,v = next((u,v) if u in seen else (v,u)
                   for u,v in edges if (u in seen)!=(v in seen))
        tree.append((u,v))
        seen.add(v)
    faces = set()
    for delta in product((-1,0,1), repeat=n-1):
        h=[0]*n
        for (u,v), s in zip(tree,delta):
            h[v]=h[u]+s
        if any(abs(h[u]-h[v])>1 for u,v in edges):
            continue
        tight=[(u,v) for u,v in edges if abs(h[u]-h[v])==1]
        if len(component(n,tight))<n:
            continue
        a=frozenset((u,v) if h[u]<h[v] else (v,u) for u,v in tight)
        faces |= {a} | {a & f for f in faces}
    return len(faces)

def equality_blocks(vertices, edges):
    if len(vertices)<=2:
        return True
    for v in vertices:
        unseen=set(vertices)-{v}
        parts=[]
        while unseen:
            block={unseen.pop()}
            while True:
                add={b for a,b in edges if a in block and b in unseen}
                add|={a for a,b in edges if b in block and a in unseen}
                if not add:
                    break
                block|=add
                unseen-=add
            parts.append(block)
        if len(parts)>1:
            return all(equality_blocks(S|{v},
                         [(a,b) for a,b in edges if a in S|{v} and b in S|{v}])
                       for S in parts)
    e={frozenset(ab) for ab in edges}
    return len(vertices)>=4 and any(
        e=={frozenset((a,b)) for a in A for b in set(vertices)-set(A)}
        for A in combinations(vertices,2))

for n in range(2,6):
    all_edges=list(combinations(range(n),2))
    rows=[]
    for mask in range(1<<len(all_edges)):
        edges=[e for i,e in enumerate(all_edges) if (mask>>i)&1]
        if len(component(n,edges))==n and not has_K4_minor(n,edges):
            s=cardinality(n,edges)
            assert (s==3**(n-1))==equality_blocks(set(range(n)),edges)
            rows.append(s)
    assert min(rows)==3**(n-1)
    print(n,len(rows),min(rows))
