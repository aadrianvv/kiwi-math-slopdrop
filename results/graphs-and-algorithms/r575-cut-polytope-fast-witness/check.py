"""Exact finite checks of signed Max-Cut contraction and its equality cases."""
from itertools import product,combinations
from random import Random

def contract(matrix):
    """Integer implementation of the arithmetic-quadratic contraction."""
    C = matrix  # overwrite; the caller keeps the original edge weights for replay
    n = len(C)
    active = list(range(n))
    d = [sum(w*w for w in row) for row in C]
    S = sum(d) // 2
    signs, constraints = {}, []
    while S:
        i = max(active, key=d.__getitem__)
        r, j = max((abs(C[i][j]), j) for j in active if j != i)
        if 3*r*r >= S:
            signs[i] = 1
            signs[j] = -1 if C[i][j] > 0 else 1
            order = [i, j]
            for k in active:
                if k in signs:
                    continue
                total = sum(C[k][a]*signs[a] for a in order)
                signs[k] = -1 if total > 0 else 1
                order.append(k)
            break
        for j in active:
            xx = C[i][j]**2
            P = d[i]*d[j]
            z = 3*S*xx - P - xx**2
            if z > 0 and z*z > 4*xx*xx*P:
                break
        else:
            raise AssertionError("no valid contraction")
        old_ij = C[i][j]
        s = 1 if old_ij > 0 else -1
        constraints.append((i, j, s))
        S -= old_ij**2
        active.remove(j)
        d[i] = 0
        for k in active:
            if k == i:
                continue
            u, v = C[i][k], C[j][k]
            w = u - s*v
            delta = w*w - u*u - v*v
            d[k] += delta
            d[i] += w*w
            S += delta
            C[i][k] = C[k][i] = w
    else:
        signs.update((i, 1) for i in active)
    for i, j, s in reversed(constraints):
        signs[j] = -s*signs[i]
    return [signs[i] for i in range(n)]

def verify(n,E,W):
    C=[[0]*n for _ in range(n)]
    for (i,j),x in zip(E,W):C[i][j]=C[j][i]=x
    S=sum(x*x for x in W); obj=lambda a:sum(x*a[i]*a[j] for (i,j),x in zip(E,W))
    got=obj(contract(C))
    assert got<=0 and 3*got*got>=S
    if n<=5:
        opt=min(obj((1,)+s) for s in product((-1,1),repeat=n-1))
        support=[(e,x) for e,x in zip(E,W) if x]
        triangle=(len(support)==3 and len(set(v for e,_ in support for v in e))==3
                  and len(set(abs(x) for _,x in support))==1 and support[0][1]*support[1][1]*support[2][1]>0)
        assert (3*opt*opt==S)==(S==0 or triangle)

counts=[]
for n,alphabet in [(3,range(-3,4)),(4,range(-2,3)),(5,range(-1,2))]:
    E=list(combinations(range(n),2));cases=0
    for W in product(alphabet,repeat=len(E)):verify(n,E,W);cases+=1
    counts.append((n,cases))
R=Random(311)
for n in range(6,13):
    E=list(combinations(range(n),2))
    for _ in range(1000):verify(n,E,[R.randint(-1000,1000) for _ in E])
print('Exhaustive cases',counts,'and 7000 seeded higher-order weighted cases passed.')
