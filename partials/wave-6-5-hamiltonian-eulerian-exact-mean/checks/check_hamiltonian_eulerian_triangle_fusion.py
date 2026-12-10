from collections import defaultdict
from itertools import permutations, product
from random import Random

def central(cycles):
    arcs=[(c[i],c[(i+1)%len(c)]) for c in cycles for i in range(len(c))]
    n=max(max(c) for c in cycles)+1
    zero=(0,)*n
    terms={zero:1}
    for u,v in arcs:
        nxt=defaultdict(int)
        for a,w in terms.items():
            for j,s in ((u,1),(v,-1)):
                if a[j]<2:
                    aa=a[:j]+(a[j]+1,)+a[j+1:]
                    nxt[aa]+=s*w
        terms={a:w for a,w in nxt.items() if w}
    return terms.get((2,)*n,0)

def test(sigma,triangles):
    n=len(sigma)
    base,*rest=triangles
    lhs=central([sigma]+triangles)
    assert lhs%4==2
    total=good=0
    for bits in product(range(2),repeat=len(rest)):
        tau=(base[0],)+tuple(x for tri,b in reversed(list(zip(rest,bits)))
                             for x in (tri if not b else tri[::-1]))+base[1:]
        assert sorted(tau)==list(range(n))
        val=central([sigma,tau])
        assert val%2==0
        total+=(-1)**sum(bits)*val
        good+=val%4==2
    assert total==lhs and good%2==1

count=0
for tail in permutations(range(1,6)):
    order=(0,)+tail
    test(tuple(range(6)),[order[:3],order[3:]])
    count+=1
rng=Random(513)
for i in range(24):
    order=list(range(9))
    rng.shuffle(order)
    test(tuple(range(9)),[tuple(order[j:j+3]) for j in range(0,9,3)])
    count+=1
print(f'{count} exact reconnection cubes passed.')
for r in (2,4):
    for k in (0,1,2):
        n=r+3*k
        sigma=tuple(range(n))
        for _ in range(6):
            order=list(range(r,n))
            rng.shuffle(order)
            test(sigma,[sigma[:r]]+[tuple(order[j:j+3]) for j in range(0,len(order),3)])
            count+=1
print(f'{count} cubes passed including residues 1 and 2.')
