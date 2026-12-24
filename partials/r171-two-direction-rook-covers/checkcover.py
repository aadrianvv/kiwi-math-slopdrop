from fractions import Fraction
if not __debug__: raise RuntimeError("Run without -O")
N=165
A=[range(37),range(37,132),range(132,N)]
B=[range(88),range(88,N)]
C=[range(40),range(40,128),range(128,N)]
rooks={}
def add(x,i,j):
    assert x not in rooks
    rooks[x]=i,j
for a in A[1]:
    for b,c in zip(B[1],list(C[0])+list(C[2]),strict=True):
        add((a,b,c),1,2)
for b in B[1]:
    for a,c in zip(A[0],C[2],strict=True):
        add((a,b,c),0,2)
for b in B[0]:
    for a,c in zip(A[0],[c for c in C[1] if (c-b)%88<37],strict=True):
        add((a,b,c),0,2)
    for a,c in zip([a for a in A[2] if (a-b)%11>=5],[c for c in C[1] if 37<=(c-b)%88<55],strict=True):
        add((a,b,c),0,2)
for c in C[1]:
    for a,b in zip(A[2],[b for b in B[0] if (c-b)%88>=55],strict=True):
        add((a,b,c),0,1)
for a in A[2]:
    for b,c in zip([b for b in B[0] if (a-b)%11<5],C[0],strict=True):
        add((a,b,c),1,2)
covered=bytearray(N**3)
for x,dirs in rooks.items():
    for d in dirs:
        stride=N**(2-d)
        base=x[0]*N**2+x[1]*N+x[2]-x[d]*stride
        for i in range(N):
            covered[base+i*stride]=1
assert all(covered) and len(rooks)==19228
print(len(rooks),len(covered),Fraction(len(rooks),N*N))
