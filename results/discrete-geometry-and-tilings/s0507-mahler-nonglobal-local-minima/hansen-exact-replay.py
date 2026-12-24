from fractions import Fraction as Q
from itertools import permutations
I=[0,1,2,4,8,5,9,10]             # stable sets as bit masks
J=[0,1,2,4,8,3,6,12]            # cliques
loI={0,1,8,9}; loJ={0,2,4,6}
V=[[1]+[(s>>i)&1 for i in range(4)] for s in I]
M=[[-1 if s&c else 1 for s in I] for c in J]
def prod(xs):
    t=1
    for x in xs:t*=x
    return t
perms=[(p,prod(1 if p[i]<p[j] else -1 for j in range(5)
               for i in range(j))) for p in permutations(range(5))]
def det(A):
    return sum(s*prod(A[i][p[i]] for i in range(5)) for p,s in perms)
for c,m in zip(J,M):
    T=[[a*x for x in v] for a,v in zip(m,V)]
    def flags(R):
        if len(R)==1:
            yield [R]
            return
        W={frozenset(i for i in R if m[i]*l[i]==b)
           for l in M for b in (1,-1)}
        W.discard(R); W.discard(frozenset())
        for F in W:
            if not any(F<G for G in W):
                for path in flags(F):
                    yield [R]+path
    D=N=0; B=[0]*8
    for path in flags(frozenset(range(8))):
        assert len(path)==5
        rows=[[sum(T[i][j] for i in F) for j in range(5)] for F in path]
        w=Q(abs(det(rows)),prod(map(len,path)))
        assert w>0
        D+=w; N+=1
        for F in path:
            for i in F:B[i]+=w/len(F)
    goal=[Q([[16,14],[14,11]][c in loJ][s in loI],4) for s in I]
    gap=[(a-b)/D for a,b in zip(goal,B)]
    assert D==(5 if c in loJ else 6)
    assert sum(gap)==0 and min(gap)>-Q(1,8)
    assert all(sum(t[j]*b for t,b in zip(T,gap))==0 for j in range(5))
    print(c,N,D,*(str(b) for b in B))
