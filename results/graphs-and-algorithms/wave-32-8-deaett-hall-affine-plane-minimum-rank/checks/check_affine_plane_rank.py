from itertools import combinations, product
Z=(0,0)
U=(1,0)
def add(a,b):
    return a[0]+b[0],a[1]+b[1]
def neg(a):
    return -a[0],-a[1]
def mul(a,b):
    c,d=a
    e,f=b
    return c*e-d*f,c*f+d*e-d*f
def conj(a):
    return a[0]-a[1],-a[1]
def gram(a,b):
    s=Z
    for u,v in zip(a,b):
        s=add(s,mul(conj(u),v))
    return s
roots=(U,(0,1),(-1,-1))
V=[(Z,U,neg(w)) for w in roots]+[(neg(w),Z,U) for w in roots]+[(U,neg(w),Z) for w in roots]
B=[(0,1,2),(3,4,5),(6,7,8)]+[(i,3+j,6+(-i-j)%3) for i,j in product(range(3),repeat=2)]
pairs=[p for b in B for p in combinations(b,2)]
assert sorted(pairs)==list(combinations(range(9),2))
P=[[Z]*12+list(v) for v in V]
for j,(p,q,r) in enumerate(B):
    P[p][j]=U
    P[q][j]=neg(gram(V[p],V[q]))
    P[r][j]=neg(gram(V[p],V[r]))
W=P+[[U if i==j else Z for i in range(15)] for j in range(12)]
assert all(gram(v,v)!=Z for v in W)
for i,j in combinations(range(21),2):
    assert (gram(W[i],W[j])!=Z)==(i<9<=j and i in B[j-9]), (i,j)
print('All 210 off-diagonal entries and 21 nonzero norms verified over Z[omega].')
