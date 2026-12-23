# Lemma 4 / Prop 3 mechanism: exhaustive checks on random DAGs with unique paths: (1.1), self terms, edge identity
import numpy as np, itertools
rng=np.random.default_rng(4); cnt=0
while cnt<3000:
    n=rng.integers(3,9); C=np.triu(rng.random((n,n))<rng.choice([.2,.35,.5]),1).astype(int); P=[np.linalg.matrix_power(C,k) for k in range(n)]
    if sum(P).max()>1: continue
    cnt+=1; D=sum(P)>0
    for x,y in zip(*np.nonzero(C)):
        for z in range(n):
            if z!=x and z!=y and D[x,z]: assert not D[z,y] and all(p[z,y]==0 for p in P)
    A,B=rng.random((n,n)),rng.random((n,n)); K=A@B-B@A
    for x,y in zip(*np.nonzero(C)):
        o=[z for z in range(n) if z not in(x,y)]
        assert abs(K[x,y]-(B[x,y]*(A[x,x]-A[y,y])+A[x,y]*(B[y,y]-B[x,x])+A[x,o]@B[o,y]-B[x,o]@A[o,y]))<1e-12
print("ok",cnt)
