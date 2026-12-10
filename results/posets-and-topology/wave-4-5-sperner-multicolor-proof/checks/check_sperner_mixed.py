from itertools import permutations, product, combinations
from math import comb
from random import Random

def parity(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])

def cells(d,q):
    Ps=[(p,parity(p)) for p in permutations(range(d))]
    for b in product(range(q),repeat=d):
        if tuple(sorted(b))!=b:
            continue
        for perm,sgn in Ps:
            v=list(b)
            V=[b]
            for i in perm:
                v[i]+=1
                V.append(tuple(v))
            if all(tuple(sorted(t))==t for t in V):
                yield V,sgn

def det(cols,Ps):
    return sum(sgn*prod_int(cols[i][p[i]] for i in range(len(cols))) for p,sgn in Ps)

def prod_int(xs):
    ans=1
    for x in xs: ans*=x
    return ans

def check(d,q,label):
    Ps=[(p,parity(p)) for p in permutations(range(d))]
    colsets=[[frozenset(c) for c in combinations(range(d),r)] for r in range(d+1)]
    targets=[tuple(q*(j>=i) for j in range(d)) for i in range(d+1)]
    total=[0]*(d+1)
    multicolor=[0]*(d+1)
    number=0
    for V,sgn in cells(d,q):
        number+=1
        L=[label[v] for v in V]
        F=[targets[i] for i in L]
        U=[tuple(y-x for x,y in zip(V[0],v)) for v in V[1:]]
        W=[tuple(y-x for x,y in zip(F[0],v)) for v in F[1:]]
        for r,Ss in enumerate(colsets):
            c=sgn*sum(det([W[i] if i in S else U[i] for i in range(d)],Ps) for S in Ss)
            if len(set(L))<=r:
                assert c==0
            else:
                multicolor[r]+=1
            total[r]+=c
    assert number==q**d
    assert total==[q**d*comb(d,r) for r in range(d+1)]
    assert all(multicolor[r]**2*d**d >= q**(2*(d-r)) for r in range(d+1))
    return number

rng=Random(17017)
checks=0
for d in range(1,5):
    for q in range(1,5):
        allowed={}
        for v in product(range(q+1),repeat=d):
            if tuple(sorted(v))!=v:
                continue
            z=(0,)+v+(q,)
            allowed[v]=[i for i in range(d+1) if z[i]<z[i+1]]
        checks+=check(d,q,{v:cols[0] for v,cols in allowed.items()})
        for _ in range(4):
            checks+=check(d,q,{v:rng.choice(cols) for v,cols in allowed.items()})
print(f"{checks:,} labeled top-cell instances checked exactly.")
