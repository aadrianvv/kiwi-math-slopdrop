from fractions import Fraction as F
from itertools import product,combinations
from random import Random

def null(A,n):
    M=[[F(v) for v in x] for x in A]; ix=[]
    for j in range(n):
        k=next((k for k in range(len(ix),len(M)) if M[k][j]),None)
        if k is None:continue
        i=len(ix);ix.append(j);M[i],M[k]=M[k],M[i]
        p=M[i][j];M[i]=[x/p for x in M[i]]
        for k,r in enumerate(M):
            if k!=i and r[j]:
                c=r[j];M[k]=[x-c*y for x,y in zip(r,M[i])]
    N=[]
    for k in range(n):
        if k in ix:continue
        w=[F(0)]*n;w[k]=1
        for j,i in enumerate(ix):w[i]=-M[j][k]
        N.append(w)
    return N
def dot(v,w):return sum(x*y for x,y in zip(v,w))
def test(A,n,C):
    if len(A)<2:A=tuple(A)+tuple(v for v in C if v not in A)[:2-len(A)]
    N=null(A,n)
    if not N:return False
    inside={s for s in C if not any(dot(v,s) for v in N)}
    t=0
    while True:
        coeff=tuple(sum(v[i]*t**j for j,v in enumerate(N)) for i in range(n))
        if all(dot(coeff,s) for s in C if s not in inside):break
        t+=1
    eps=F(1,2*(1+sum(abs(x) for x in coeff)))
    def vertex(s):
        return ((1-eps*dot(coeff[1:],s[1:]))/(s[0]+eps*coeff[0]),)+s[1:]
    yes=set()
    for s in C:
        v=vertex(s);w=vertex(tuple(-x for x in s))
        for eta in (v,w):
            assert all(-1<=x<=1 for x in eta[1:])
            assert all(sign*eta[0]+eps*dot(coeff,eta)<=1 for sign in (-1,1))
        if v[0]+w[0]==0:yes.add(s)
    assert yes==inside and set(A)<=yes and len(yes)<len(C)
    return True

for n in range(3,6):
    C=[(1,)+s for s in product((-1,1),repeat=n-1)]
    num=0
    for k in range(n+1):
        for A in combinations(C,k):
            num+=test(A,n,C)
    print(n,num,'exhaustive deficient prescriptions',flush=True)
rng=Random(512112)
for n in range(6,10):
    C=[(1,)+s for s in product((-1,1),repeat=n-1)]
    num=sum(test(rng.sample(C,rng.randrange(2,n)),n,C) for _ in range(60))
    print(n,num,'additional exact rational prescriptions',flush=True)
