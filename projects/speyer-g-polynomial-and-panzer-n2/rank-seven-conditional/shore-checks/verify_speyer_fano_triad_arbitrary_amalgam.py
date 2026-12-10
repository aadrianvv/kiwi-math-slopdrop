from random import Random
from itertools import combinations
from functools import lru_cache
from verify_speyer_ballot_divided_symmetrization import cyc,components,one
from verify_speyer_free_separator_transfer import vamos
from verify_speyer_two_ray_terminal_grouping import cols

def dual(R):
    E=len(R)-1
    return tuple(X.bit_count()+R[E^X]-R[E] for X in range(E+1))

@lru_cache(None)
def sub(S):
    x=S;out=[]
    while True:
        out.append(x)
        if not x:return tuple(out)
        x=(x-1)&S

def amalgam(R, S, q):
    # The last q old elements of R are the first q elements of S.
    n=len(R).bit_length()-1;m=len(S).bit_length()-1
    d=(1<<q)-1
    n0=n-q
    E=len(R)-1
    out=[]
    for fs in range(1<<(n+m-q)):
        a=fs&E;b=(fs>>n0)&((1<<m)-1);x=a>>n0
        out.append(min(R[a|(j<<n0)]+S[b|j]-S[x|j] for j in sub(d^x)))
    return tuple(out)

def check(R):
    n=len(R).bit_length()-1;u=R[-1];E=len(R)-1
    assert n==2*u-1 and len(components(E,R.__getitem__))==1
    # D is the last three original elements.
    H=(1<<(n-3))-1
    assert R[H]==u-1 and all(R[H|(1<<i)]==u for i in range(n-3,n))
    # K4 boundary edges opposite vertices i, followed by the star edges at i.
    K4=cols([6,5,3,1,2,4])
    P=amalgam(dual(R),K4,3)
    N=dual(P)
    assert N[-1]==u+2
    # Fano triangle in natural order [1,2,3], then all affine points.
    M=amalgam(N,cols([1,2,3,4,5,6,7]),3)
    assert M[-1]==u+3
    eN=len(N)-1;eM=len(M)-1
    cycN=cyc(eN,N.__getitem__);cycM=cyc(eM,M.__getitem__)
    a=one(u+2,eN.bit_count(),cycN,u)
    b=one(u+3,eM.bit_count(),cycM,u+1)
    assert b==5*a,(a,b,R)
    print(u,n,'old min d',min(2*k-x.bit_count() for x,k in cyc(E,R.__getitem__)),'right',a,'glued',b,flush=True)

def ranks(V,p):
    def rk(X):
        B={}
        for i,v in enumerate(V):
            if not (X>>i&1):continue
            w=list(v)
            for k in range(len(w)):
                q=w[k]%p
                if not q:continue
                if k not in B:
                    iv=pow(q,-1,p)
                    B[k]=[(s*iv)%p for s in w];break
                w=[(a-q*b)%p for a,b in zip(w,B[k])]
        return len(B)
    return tuple(rk(X) for X in range(1<<len(V)))

def uniform_hyperplane(u):
    n=2*u-1;H=(1<<(n-3))-1
    return tuple(min(u,X.bit_count(),u-1+(X&~H).bit_count()) for X in range(1<<n))

def vamos_core():
    _,n,fs=vamos
    R0=tuple(min((4,X.bit_count())+tuple(k+(X&~F).bit_count() for F,k in fs)) for X in range(1<<n))
    R=tuple(R0[X&255]+(X>>8).bit_count() for X in range(1<<11))
    R+=tuple(min(7,k+1) for k in R)
    R+=tuple(min(7,k+1) for k in R)
    return R
if __name__=='__main__':
    Q=Random(8823)
    for u in (4,5,6):
        check(uniform_hyperplane(u))
        for _ in range(2):
            V=[tuple(Q.randrange(5) for j in range(u-1))+(0,) for i in range(2*u-4)]
            V+=[tuple(Q.randrange(5) for j in range(u-1))+(1,) for i in range(3)]
            R=ranks(V,5);E=len(R)-1
            if len(components(E,R.__getitem__))!=1:continue
            if min(R[(1<<i)|(1<<j)] for i,j in combinations(range(len(V)),2))<2:continue
            if R[(1<<(len(V)-3))-1]!=u-1:continue
            check(R)
    check(vamos_core())
