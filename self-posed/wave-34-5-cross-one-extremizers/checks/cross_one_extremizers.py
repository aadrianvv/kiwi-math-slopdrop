from itertools import product, permutations

def examples(n):
    base=[
      ([(1,)],[(1,)]),
      ([(x,1-x) for x in range(2)],[(1,1)]),
      ([(1-x,x,x) for x in range(2)],[(1,y,1-y) for y in range(2)]),
      ([(x,x,1-x,1-x) for x in range(2)],[(y,1-y,z,1-z) for y,z in product(range(2),repeat=2)]),
    ]
    def packed(F,p):return sum(1<<sum(1<<p[j] for j,b in enumerate(x) if b) for x in F)
    pairs=set()
    for c,(A,B) in enumerate(base,1):
      if c>n:break
      for flags in product(range(2),repeat=n-c):
        A1=[x+tuple(a if f else 0 for a,f in zip(y,flags)) for x in A
            for y in product(range(2),repeat=n-c) if all(f or not a for a,f in zip(y,flags))]
        B1=[x+tuple(0 if f else a for a,f in zip(y,flags)) for x in B
            for y in product(range(2),repeat=n-c) if all(not f or not a for a,f in zip(y,flags))]
        for p in permutations(range(n)):
            x,y=packed(A1,p),packed(B1,p)
            pairs.add((x,y));pairs.add((y,x))
    return pairs

for n in range(1,5):
    u=1<<n;allB=(1<<u)-1
    cross=[sum(1<<j for j in range(u) if (i&j).bit_count()==1) for i in range(u)]
    preds=examples(n)
    blockers=[allB]*(1<<u)
    top=1<<(n-1);found=set()
    for A in range(1,1<<u):
        b=A&-A
        B=blockers[A]=blockers[A^b]&cross[b.bit_length()-1]
        r=A.bit_count()*B.bit_count()
        assert r<=top
        if r==top:found.add((A,B))
        if 4*r>3*top:assert any(A&~AA==0 and B&~BB==0 for AA,BB in preds)
    assert found==preds,(n,len(found),len(preds))
    print(n,len(found),'labelled ordered extremal pairs; sharp containment test passed')
