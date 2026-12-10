# Independent build of the truncated F8 orthogonal polarity graph (verification campaign).
# GF(8) realised as F2[t]/(t^3+t^2+1) (a different modulus from the bundled script).
from itertools import combinations, product
def gmul(a,b):
    r=0
    for i in range(3):
        if (b>>i)&1: r^=a<<i
    for i in (4,3):
        if (r>>i)&1: r^=0b1101<<(i-3)
    return r
assert all(any(gmul(a,b)==1 for b in range(1,8)) for a in range(1,8))
# projective points: normalise first nonzero coordinate to 1
pts=[p for p in product(range(8),repeat=3) if any(p) and p[[i for i in range(3) if p[i]][0]]==1]
assert len(pts)==73
dot=lambda x,y: gmul(x[0],y[0])^gmul(x[1],y[1])^gmul(x[2],y[2])
adj={p:{q for q in pts if q!=p and dot(p,q)==0} for p in pts}
E73=sum(map(len,adj.values()))//2
absn=[p for p in pts if dot(p,p)==0]
print('73 points, edges',E73,'absolute points',len(absn))
rm=[(1,1,1),(1,0,1),(1,1,0)]
V=[p for p in pts if p not in rm]
A={p:adj[p]-set(rm) for p in V}
E=sum(map(len,A.values()))//2
# C4 check: explicit search for 4-cycles a-b-c-d-a with distinct vertices
idx={p:i for i,p in enumerate(V)}
c4=0
for a,c in combinations(V,2):
    if len(A[a]&A[c])>=2: c4+=1
from collections import Counter
print('70 vertices:',len(V),'edges:',E,'pairs with >=2 common nbrs:',c4,'degree profile:',sorted(Counter(len(A[p]) for p in V).items()))
# best 3-vertex deletion from the 73-vertex graph
best=max(E73-sum(len(adj[x]) for x in T)+sum(1 for x,y in combinations(T,2) if y in adj[x]) for T in combinations(pts,3))
print('max edges over all 3-vertex deletions of ER_8:',best)
