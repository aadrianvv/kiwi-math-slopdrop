from itertools import combinations
from functools import lru_cache

def parts(keep, edges):
    groups = []
    remaining = set(keep)
    while remaining:
        group = {remaining.pop()}
        last = 0
        while len(group) != last:
            last = len(group)
            for x, y in edges:
                if x in group and y in remaining:
                    group.add(y)
                elif y in group and x in remaining:
                    group.add(x)
            remaining.difference_update(group)
        groups.append(group)
    return groups

def verify(n, edges):
    V = set(range(n))
    if len(parts(V, edges)) != 1:
        return 0
    full = (1 << n) - 1
    leaves = set()
    for tree in combinations(edges, n-1):
        if len(parts(V, tree)) == 1:
            deg = [0]*n
            for x, y in tree:
                deg[x] += 1
                deg[y] += 1
            leaves.add(sum(1 << x for x in V if deg[x] == 1))
    X = sum(1 << v for v in V if len(parts(V-{v}, edges)) == 1)
    separators = []
    for S in range(1, full):
        if any(s & S == s for s in separators):
            continue
        if len(parts({v for v in V if not S >> v & 1}, edges)) >= 2:
            separators.append(S)
    if not separators:
        assert len(edges) == n*(n-1)//2
        separators = [full]
    valid = [L for L in range(full+1) if L & X == L and not any(S & L == S for S in separators)]
    assert set(valid) == {L for L in range(full+1) if any(L & T == L for T in leaves)}
    @lru_cache(None)
    def cover(mask):
        if not mask:
            return 0
        v = mask & -mask
        return 1+min(cover(mask & ~t) for t in leaves if t & v)
    @lru_cache(None)
    def color(mask):
        if not mask:
            return 0
        v = mask & -mask
        return 1+min(color(mask ^ t) for t in valid if t & mask == t and t & v)
    assert cover(X) == color(X)
    return 1

graphs = 0
for n in range(3, 6):
    pool = list(combinations(range(n), 2))
    for mask in range(1 << len(pool)):
        graphs += verify(n, [e for i,e in enumerate(pool) if mask >> i & 1])

necklaces = 0
for r in range(4, 13):
    for d in range(2, 8):
        V = set(range(r*d))
        blocks = [(i,(i+1)%r,*range(r+i*(d-1),r+(i+1)*(d-1))) for i in range(r)]
        E = set().union(*(set(combinations(sorted(block),2)) for block in blocks))
        assert min(sum(v in e for e in E) for v in V) == d
        assert all(len(parts(V-{v}, E)) == 1 for v in V)
        assert all(len(parts(V-{u,v}, E)) > 1 for u,v in combinations(range(r), 2))
        for c in range(r):
            T = {tuple(sorted(block[:2])) for block in blocks if block[0] != c}
            T.update(tuple(sorted((block[0] if block[0] != c else block[1], v)))
                     for block in blocks for v in block[2:])
            assert T <= E and len(T) == len(V)-1 and len(parts(V, T)) == 1
            assert all(sum(v in e for e in T) == 1 for v in V if v == c or v >= r)
        necklaces += 1
print(f'{graphs} labeled connected graphs through order 5; {necklaces} clique necklaces with direct tree witnesses.')
