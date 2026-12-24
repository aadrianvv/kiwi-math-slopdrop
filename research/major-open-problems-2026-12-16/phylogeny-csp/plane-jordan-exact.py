from itertools import permutations, product
from functools import lru_cache

@lru_cache(None)
def trees(lo, hi):
    if lo + 1 == hi:
        return (lo,)
    return tuple((left, right) for mid in range(lo + 1, hi)
                 for left in trees(lo, mid) for right in trees(mid, hi))

def restrict(tree, labels):
    if isinstance(tree, int):
        return labels.index(tree) if tree in labels else None
    a, b = [restrict(t, labels) for t in tree]
    return b if a is None else a if b is None else (a, b)

def triple_records(kind):
    q = [[(T,p) for p in permutations(range(4))] for T in trees(0,4)]
    shapes = trees(0,3)
    out = []
    for w in product(range(4), repeat=2):
        def hit(T, p, a, b):
            labels = sorted((p,a,b))
            return w[shapes.index(restrict(T, labels))] == labels.index(p)
        if all(not hit(T,p,a,b) or (hit(T,p,s,b) or
               (hit(T,p,a,s) if kind == "B" else hit(T,s,a,b)))
               for line in q for T,(p,a,b,s) in line):
            out.append(w)
    return out

def quartet_records():
    codes = {(0,1):1, (2,3):1, (0,2):2, (1,3):2, (0,3):3, (1,2):3}
    shapes = trees(0,4)
    q = []
    for T in trees(0,5):
        def index(p,a,b,c):
            labels = sorted((p,a,b,c))
            pair = tuple(sorted((labels.index(p), labels.index(a))))
            return shapes.index(restrict(T,labels)), codes[pair]
        q += [(index(p,a,b,c), index(s,a,b,c), index(p,a,b,s))
              for p,a,b,c,s in permutations(range(5))]
    return [w for w in product(range(4), repeat=5)
            if all(w[i] != a or w[j] == b or w[k] == c
                   for (i,a),(j,b),(k,c) in q)]

assert triple_records("B") == [(1,1),(3,3)]
assert triple_records("C") == [(0,0),(0,2),(2,2),(3,3)]
assert quartet_records() == [(0,0,0,0,0),(1,1,1,1,1),(1,3,1,3,1)]
print("Jordan table checks passed")
