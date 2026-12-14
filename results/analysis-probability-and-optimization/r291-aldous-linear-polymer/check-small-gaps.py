import numpy as np
from math import factorial
from collections import Counter

def partitions(n, least=1):
    if not n:
        yield ()
    for i in range(least, n+1):
        for rest in partitions(n-i, i):
            yield (i,)+rest

def matrices(n,beta):
    ps=list(partitions(n))
    ix={t:i for i,t in enumerate(ps)}
    weights=np.array([(n*beta)**len(p)/np.prod([factorial(k) for k in Counter(p).values()]) for p in ps])
    G=np.zeros((len(ps), len(ps)))
    for i,p in enumerate(ps):
        for a,s in enumerate(p):
            for cut in range(1,s):
                G[i,ix[tuple(sorted(p[:a]+p[a+1:]+(cut,s-cut)))]] += beta
            for b in range(a+1,len(p)):
                dest=tuple(sorted(tuple(x for j,x in enumerate(p) if j not in (a,b))+(s+p[b],)))
                G[i,ix[dest]]+=2/n
        G[i,i]=-G[i,:].sum()
    assert np.allclose(weights[:,None]*G,(weights[:,None]*G).T)
    S=np.sqrt(weights[:,None]/weights[None,:])*G
    r=np.arange(1,n,dtype=float)
    up=beta*(n-r-1);down=r*(r-1)/n
    A=np.diag(up+down+beta+2*r/n)
    off=-np.sqrt(up[:-1]*down[1:])
    A+=np.diag(off,1)+np.diag(off,-1)
    return S,A
for n in range(2,17):
    for beta in (1e-4,1/n**2,.3/n,1/n,.1,1,7):
        S,A=matrices(n,beta)
        l=np.linalg.eigvalsh(-S)[1]
        h=np.linalg.eigvalsh(A)[0]
        u=(beta**2+4*beta)**.5
        assert np.isclose(l,h), (n,beta,l,h)
        assert max(beta+2/n,u-6/n)-1e-8 <= l <= u+2/n+1e-8
print('105 direct partition-vs-count gap comparisons passed, n=2..16')
