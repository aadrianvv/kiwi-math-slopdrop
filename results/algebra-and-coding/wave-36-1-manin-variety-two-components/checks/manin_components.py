"""Finite exact checks supplementary to the characteristic-free arguments."""
from itertools import product

def rank(rows,p):
    A=[[x%p for x in row] for row in rows]
    r=0
    for j in range(len(A[0])):
        i=next((i for i in range(r,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[r]=A[r],A[i]
        t=pow(A[r][j],-1,p)
        A[r]=[x*t%p for x in A[r]]
        for k in range(r+1,len(A)):
            c=A[k][j]
            if c:
                A[k]=[(x-c*y)%p for x,y in zip(A[k],A[r])]
        r+=1
        if r==len(A):break
    return r
def zero(n):return [[0]*n for _ in range(n)]
def unit(n,i,j):
    M=zero(n);M[i][j]=1;return M
def multiply(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
def comm(A,B):
    return [[x-y for x,y in zip(a,b)] for a,b in zip(multiply(A,B),multiply(B,A))]
def add(A,B):
    return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def flatten(*Ms):return [x for M in Ms for row in M for x in row]
for p in (2,3,5,7,11):
    for n in range(2,min(p,7)+1):
        H=zero(n);S=zero(n);O=zero(n)
        for i in range(n):H[i][i]=i;S[i][(i+1)%n]=1
        cols=[];audit=[]
        for i,j in product(range(n),repeat=2):
            E=unit(n,i,j)
            cols.append(flatten(comm(H,E),O,comm(S,E)))
            cols.append(flatten(O,comm(S,E),comm(H,E)))
            audit.extend((
                flatten(O,O,comm(E,H)),
                flatten(O,comm(E,H),O),
                flatten(comm(H,E),O,O),
                flatten(O,O,comm(H,E))))
        assert 2*n*n-rank(cols,p)==3
        assert 4*n*n-rank(audit,p)==n*n+3*n
        print(p,n,'linear kernel/jacobian exact')
    # Direct structural count from original equations, via a linear system in c,d.
    n=2; O=zero(n)
    units=[unit(n,i,j) for i,j in product(range(n),repeat=2)]
    mats=[(u[:2],u[2:]) for u in product(range(p),repeat=4)]
    if p<=5:
        total=0
        for A,B in product(mats,repeat=2):
            rows=[r for E in units for r in (
                flatten(comm(A,E),O,comm(B,E)),
                flatten(O,comm(B,E),comm(A,E)))]
            total+=p**(8-rank(rows,p))
        assert total==p**7*(p**4+2*p**3-p-1)
        print(p,'n=2 full point count:',total)
