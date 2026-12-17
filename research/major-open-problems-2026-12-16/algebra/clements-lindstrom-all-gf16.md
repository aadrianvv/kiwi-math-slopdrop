# Independent characteristic-two check of cyclic wraps and specialized donor pivots

This standalone Python script checks the matrix identities used in the full theorem over GF(16), for sizes 2 through 8. Expected output is `35 84`: exactly 35 cyclic wrap cases and 84 donor-pivot cases. This arithmetic replay is supplemental and not part of the proof.

```python
# Exact GF(16) smoke test of weighted cyclic wraps and the specialized donor pivot.
from itertools import product

def m(a,b):
    v=0
    while b:
        if b&1: v ^= a
        b >>= 1
        a <<= 1
        if a&16: a ^= 19  # X^4 + X + 1
    return v
def pw(a,n):
    v=1
    for _ in range(n): v=m(v,a)
    return v
def xor(values):
    v=0
    for a in values: v ^= a
    return v
def mat(e,diag=0): return [[diag if i==j else 0 for j in range(e)] for i in range(e)]
def add(A,B): return [[a^b for a,b in zip(u,v)] for u,v in zip(A,B)]
def prod(A,B):
    return [[xor(m(A[i][r],B[r][j]) for r in range(len(A)))
             for j in range(len(A))] for i in range(len(A))]
def preflags(e):
    P=mat(e,1); flags=[]
    for h in range(e):
        f=[pw(j+1,h) for j in range(e)]
        g=[xor(m(f[i],P[i][j]) for i in range(e)) for j in range(e)]
        assert all(g)
        c=[m(g[j],pw(g[(j+1)%e],14)) for j in range(e)]
        flags.append(c)
        U=mat(e,1)
        for j in range(e): U[(j+1)%e][j]=c[j]
        P=prod(P,U)
    assert P==mat(e)
    return flags
def polyprefix(e,flags,w,start=0):
    P=[mat(e,1)]; rows=[P]
    for h in range(e):
        U=mat(e)
        for j in range(e): U[(j+1)%e][j]=m(flags[(start+h)%e][j],w[j])
        Q=[mat(e) for _ in range(len(P)+1)]
        for t,A in enumerate(P):
            Q[t]=add(Q[t],prod(A,U)); Q[t+1]=add(Q[t+1],A)
        P=Q;rows.append(P)
    return rows
wraps=pivots=0
for e in range(2,9):
    F=preflags(e)
    for start in range(e):
        w=[j+1 for j in range(e)]
        P=polyprefix(e,F,w,start)[e]
        W=1
        for z in w: W=m(W,z)
        assert P[0]==mat(e,W) and all(A==mat(e) for A in P[1:e]) and P[e]==mat(e,1)
        wraps+=1
    for beta in range(1,e):
        for alpha in range(beta):
            d=beta-alpha
            order=[0]*e; order[d-1]=2; order[d]=1
            rest=iter(range(3,e+1))
            for j in range(e):
                if not order[j]: order[j]=next(rest)
            M=polyprefix(e,F,[1^a for a in order])[beta]
            Q=polyprefix(e,F,[2^a for a in order])
            for r in range(beta,alpha,-1):
                D=M[r]
                for t,B in enumerate(Q[r]): M[t]=add(M[t],prod(B,D))
            assert M[alpha][d][0] != 0
            pivots+=1
print(wraps,pivots)
```
