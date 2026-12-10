from itertools import combinations
from pathlib import Path
from random import Random

# Each 3-space over F_2 is the nonempty XOR-span of an independent triple.
S=set()
for a,b,c in combinations(range(1,32),3):
    sp={a,b,c,a^b,a^c,b^c,a^b^c}
    if len(sp)==7 and 0 not in sp:
        S.add(sum(1<<(x-1) for x in sp))
S=sorted(S); n=len(S)
assert n==155
T=set([i for i,s in enumerate(S) if s&1][:31])
assert len(T)==31
edges=[(i,j) for i in range(n) for j in range(i,n)]

def evaluate(colors):
    assert len(colors)==len(edges)
    rows=[[0]*31 for _ in S]
    for (i,j),c in zip(edges,colors):
        mustzero=i in T and j in T
        assert (mustzero and c==0) or (not mustzero and ((S[i]&S[j])>>c)&1)
        rows[i][c]+=1
        if i!=j:rows[j][c]+=1
    assert all(sum(r)==n for r in rows)
    # This is exact maximum matching in the disjoint complete-bipartite
    # row color blocks, with no restriction on x and y yet.
    H=max(sum(min(x,y) for x,y in zip(rows[i],rows[j])) for i,j in combinations(range(n),2))
    return H

def recipe(method):
    r=Random(method) if isinstance(method,int) else None
    for i,j in edges:
        common=S[i]&S[j]
        if i in T and j in T: yield 0; continue
        if common>1: common&=~1
        choices=[c for c in range(31) if (common>>c)&1]
        yield (choices[-1] if method=='max' else choices[0] if method=='min' else r.choice(choices))

witness=Path(__file__).with_name('medial_magma_q2_colors.txt')
certificate=[int(c) for c in witness.read_text().split()]
assert len(certificate)==len(edges)
H=evaluate(certificate)
assert H==77
print('Explicit 155-element certificate; unrestricted maximum',H,'source maximum',H-1)
