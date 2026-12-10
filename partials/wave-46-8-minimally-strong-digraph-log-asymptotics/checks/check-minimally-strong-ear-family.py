from itertools import permutations, product

def strong(V,E):
    for sign in (False,True):
        reached={0}
        while True:
            new=reached|{(u if sign else v) for u,v in E
                         if (v if sign else u) in reached}
            if new==reached:break
            reached=new
        if reached!=V:return False
    return True

tests=0
for d,q,v in [(3,1,3),(4,2,2),(5,2,3),(6,3,3),(7,3,2)]:
    controls=set(range(q))
    V=set(range(d+v))
    seen=set()
    for other in permutations(range(q,d)):
        base=list(other)
        for i in range(q):base.insert(2*i,i)
        assert base[0]==0
        cycle=set(zip(base,base[1:]+base[:1]))
        for ends in product(tuple(product(controls,repeat=2)),repeat=v):
            E=cycle.copy()
            for w,(a,b) in enumerate(ends,d):
                E.add((a,w))
                E.add((w,b))
            assert len(E)==d+2*v
            assert strong(V,E)
            assert all(not strong(V,E-{e}) for e in E)
            key=frozenset(E)
            assert key not in seen
            seen.add(key)
            tests+=1
print(tests,'distinct labelled digraphs independently checked for strong connectivity and every-arc minimality.')
