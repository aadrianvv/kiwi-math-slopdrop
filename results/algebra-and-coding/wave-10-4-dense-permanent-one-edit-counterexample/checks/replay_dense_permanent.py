"""Independent subset-DP permanent and elimination checks for n=18."""
from itertools import product
B=((0,1,1),(1,0,1),(1,1,1))
n=18
M=[[1-int(i//3==j//3 and B[i%3][j%3]) for j in range(n)] for i in range(n)]
def per(A):
    m=len(A); z=[0]*(1<<m); z[0]=1
    masks=[sum(x<<j for j,x in enumerate(row)) for row in A]
    for s in range((1<<m)-1):
        if not z[s]: continue
        rem=masks[s.bit_count()]&~s
        while rem:
            b=rem&-rem; rem-=b
            z[s|b]=(z[s|b]+z[s])%3
    return z[-1]
def rank(A):
    A=[row[:] for row in A]; m=len(A); r=0
    for j in range(m):
        k=next((k for k in range(r,m) if A[k][j]),None)
        if k is None: continue
        A[k],A[r]=A[r],A[k]; c=A[r][j]
        A[r]=[x*c%3 for x in A[r]]
        for k in range(r+1,m):
            c=A[k][j]
            if c: A[k]=[(x-c*y)%3 for x,y in zip(A[k],A[r])]
        r+=1
    return r
assert rank(M)==n and per(M)==0
for i,j in product(range(3),range(6)):
    A=[[x for c,x in enumerate(row) if c!=j] for r,row in enumerate(M) if r!=i]
    assert per(A)==0,(i,j)
print("n=18: full rank, zero permanent, all cofactors zero via 18 block-orbit representatives")
