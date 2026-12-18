from fractions import Fraction as Q
from itertools import product

# Canonical partitions are restricted-growth strings.
def can(a):
    index={}
    return tuple(index.setdefault(x,len(index)) for x in a)
def words(n):
    out=[()]
    for _ in range(n):
        out=[p+(j,) for p in out for j in range(2+max(p,default=-1))]
    return out
def perm(p,pi):
    return can(p[i] for i in pi)
J=(0,2,1,4,3)   # interchange the layers at both ports
S=(0,3,4,1,2)   # interchange the ports
R=[p for p in words(5) if p<perm(p,J) and 0 in p[1:]]
idx={p:(i,1) for i,p in enumerate(R)}
idx.update({perm(p,J):(i,-1) for i,p in enumerate(R)})
n=len(R)
assert n==16
def join(pieces,keep):
    par=list(range(7))
    def find(x):
        while par[x]!=x:
            x=par[x]
        return x
    for p,loc in pieces:
        first={}
        for b,x in zip(p,loc):
            par[find(x)]=find(first.setdefault(b,x))
    return can(find(x) for x in keep)
E=[(0,1,2,3)]
H=[(0,1,0,2),(0,1,2,1)] # a single open horizontal copy
def zeros():
    return [[0]*n for _ in R]
def insert(row,p):
    if p in idx:
        j,s=idx[p]
        row[j]+=s
def update(g,h,post):
    m=zeros()
    for i,p in enumerate(R):
        for z,w in product(g,h):
            pieces=[(p,range(5)),(z,(1,2,5,6)),(w,(3,4,5,6))]
            if post: pieces.append(((0,0),(5,6)))
            insert(m[i],join(pieces,(0,5,6,3,4)))
    return m
def tr(A):
    return list(zip(*A))
def mm(A,B):
    return [[sum(x*y for x,y in zip(a,b)) for b in tr(B)] for a in A]
def mv(A,v):
    return [sum(x*y for x,y in zip(a,v)) for a in A]
def sub(A,p):
    return [[a[j] for j in p] for a in A]
swap=zeros()
for i,r in enumerate(R):
    insert(swap[i],perm(r,S))
M=[]
for g,h,p in product((H,E),(E,H),(0,1)):
    m=update(g,h,p)
    M += [m,mm(mm(swap,m),swap)]
assert len({tuple(map(tuple,m)) for m in M})==16

I=[]
for g,post in product((E,H),(0,1)):
    row=[0]*n
    for e in g:
        pieces=[(e,(1,2,3,4)),((0,0),(0,1))]
        if post: pieces.append(((0,0),(3,4)))
        insert(row,join(pieces,range(5)))
    I.append(row)
F=[[(r[0]==r[1])-(r[0]==r[2]) for r in R],
   [(r[0]==r[3])-(r[0]==r[4]) for r in R]]

def rref(A):
    A=[list(map(Q,a)) for a in A]
    i=0
    piv=[]
    for j in range(len(A[0])):
        k=next((k for k in range(i,len(A)) if A[k][j]),None)
        if k is None: continue
        A[i],A[k]=A[k],A[i]
        c=A[i][j]
        A[i]=[x/c for x in A[i]]
        for k in range(len(A)):
            if k==i: continue
            d=A[k][j]
            if d: A[k]=[x-d*y for x,y in zip(A[k],A[i])]
        i+=1
        piv.append(j)
        if i==len(A):break
    return piv,A[:i]

# Exact phase-I simplex: solve G^T x=b with x>=0.
# Add artificial variables forming the initial identity basis after making b>=0.
def cone(G,b):
    if not any(b): return True
    d=len(b)
    k=len(G)
    A=[]
    for i,t in enumerate(b):
        s=1 if t>=0 else -1
        A.append([Q(s*v[i]) for v in G]+[Q(i==j) for j in range(d)]+[Q(abs(t))])
    basis=list(range(k,k+d))
    while True:
        c=[1 if j>=k else 0 for j in basis]
        enter=next((j for j in range(k+d) if j not in basis and
                    (j>=k)-sum(c[i]*A[i][j] for i in range(d))<0),None)
        if enter is None:
            return sum(c[i]*A[i][-1] for i in range(d))==0
        cand=[i for i in range(d) if A[i][enter]>0]
        assert cand # the nonnegative artificial objective cannot be unbounded below
        i=min(cand,key=lambda i:(A[i][-1]/A[i][enter],basis[i]))
        a=A[i][enter]
        A[i]=[u/a for u in A[i]]
        for j in range(d):
            if j==i: continue
            x=A[j][enter]
            if x: A[j]=[v-x*u for v,u in zip(A[j],A[i])]
        basis[i]=enter

# Explicit dual cone rays, in pivot coordinates from rref().
RAYS = [[[0,0,0,0,0,-1,1,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,1,0,0],[0,0,0,0,1,0,0,0],[0,0,0,1,0,0,0,0],[0,1,-1,0,0,0,0,0],[0,1,-1,0,0,1,-1,1],[0,1,1,0,0,0,0,0],[0,1,1,0,0,1,-1,1],[1,0,0,0,0,-1,1,0],[1,0,0,0,0,0,0,1],[1,1,-1,0,0,0,0,0],[1,1,-1,0,0,1,-1,1],[1,1,0,0,0,1,-1,0],[1,1,1,0,0,1,-1,0]],
 [[0,0,-1,0,1,0,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,0],[0,1,0,-1,0,0,0,0],[0,1,0,1,0,0,0,0],[0,1,1,-1,-1,1,0,0],[0,1,1,1,-1,1,0,0],[1,0,-1,0,1,0,0,0],[1,0,0,0,0,1,0,0],[1,1,0,1,0,0,0,0],[1,1,1,-1,-1,0,0,0],[1,1,1,0,-1,0,0,0],[1,1,1,1,-1,1,0,0]],
 [[0,0,1],[0,1,0],[1,0,0]],
 [[0,0,1],[0,1,0],[1,0,0]],
 [[-1,0,0,1,0,-1,0,0],[-1,0,1,0,0,0,-1,0],[-1,0,1,1,0,-1,0,-1],[0,0,-1,1,0,-1,0,1],[0,0,0,0,0,0,-1,1],[0,0,0,0,0,0,1,0],[0,0,0,0,0,1,0,0],[0,0,0,0,1,0,0,0],[0,0,1,-1,0,1,-1,1],[0,1,0,1,-1,-1,0,-1],[1,0,0,1,0,-1,0,0],[1,0,1,0,0,0,-1,0],[1,0,1,1,0,-1,0,-1],[1,1,-1,1,-1,0,0,1],[1,1,-1,1,0,-1,0,1],[1,1,-1,1,0,0,-1,1],[1,1,0,0,-1,0,-1,1],[1,1,0,1,-1,-1,0,-1],[1,1,1,-1,0,1,0,1]],
 [[0,-1,0,1,0,0,0,-1],[0,-1,1,0,-1,0,0,0],[0,-1,1,1,0,-1,0,-1],[0,0,-1,1,0,1,0,-1],[0,0,0,0,-1,1,0,0],[0,0,0,0,0,0,0,1],[0,0,0,0,0,0,1,0],[0,0,0,0,1,0,0,0],[0,0,1,-1,-1,1,0,1],[0,1,0,1,0,0,0,-1],[0,1,1,0,-1,0,0,0],[0,1,1,1,0,-1,0,-1],[1,0,0,1,0,-1,-1,-1],[1,1,-1,1,-1,1,0,0],[1,1,-1,1,0,1,-1,0],[1,1,-1,1,0,1,0,-1],[1,1,0,0,-1,1,-1,0],[1,1,0,1,0,-1,-1,-1],[1,1,1,-1,0,1,0,1]],
 [[0,1],[1,0]],
 [[0,1],[1,0]],
 [[1]],
 [[1]],
 [[1]],
 [[1]],
 [[1]],
 [[1]],
 [[1]],
 [[1]]]

P,U=zip(*(rref(m) for m in M))
# Verify the chart reconstruction and both starting/terminal inequalities.
assert [len(p) for p in P]==[8,8,3,3,8,8,2,2,1,1,1,1,1,1,1,1]
assert all(min(mv(I,f))>=0 for f in F)
checks=0
for i,(p,u,g) in enumerate(zip(P,U,RAYS)):
    assert all(len(z)==len(p) for z in g)
    assert mm(sub(M[i],p),u)==M[i]
    w=mm(I,sub(M[i],p))
    for z in g:
        assert min(mv(w,z))>=0
    for f in F:
        assert cone(g,mv(u,f)),(i,"terminal")
        checks+=1
    for j,m in enumerate(M):
        K=mm(u,sub(m,P[j]))
        for k,z in enumerate(RAYS[j]):
            assert cone(g,mv(K,z)),(i,j,k)
            checks+=1
print("PASS",n,len(M),sum(map(len,RAYS)),checks)

