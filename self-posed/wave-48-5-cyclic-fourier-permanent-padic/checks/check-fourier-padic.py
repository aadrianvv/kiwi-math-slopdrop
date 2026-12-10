from collections import defaultdict
from functools import lru_cache
from math import factorial
from fractions import Fraction


def vp(x,p):
    x=abs(x)
    assert x
    v=0
    while x%p==0:
        v+=1
        x//=p
    return v

def mod(q,m):
    q=Fraction(q)
    return q.numerator*pow(q.denominator,-1,m)%m

def direct(n,p,D):
    dp={0:[1]+[0]*(n-1)}
    for mask in range(1,(1<<n)):
        row=mask.bit_count()-1
        out=[0]*n
        for j in range(n):
            if mask>>j&1:
                for t,c in enumerate(dp[mask^(1<<j)]):
                    out[(t+row*j)%n]+=c
        dp[mask]=out
    # Trace the root-of-unity sum to evaluate it in Q.
    phi=n-n//p
    tr=lambda t: phi if t==0 else (-n//p if t%(n//p)==0 else 0)
    S=Fraction(sum(tr(t)*c for t,c in enumerate(dp[(1<<n)-1])),phi)
    assert S.denominator==1
    return mod(S/factorial(n),p**D)

@lru_cache(None)
def ordered(n,sizes):
    sizes=sizes[:-1]
    r=len(sizes)
    if r==0:return 1
    cur={(0,)*(2*r):1}
    for x in range(n):
        nxt=defaultdict(int)
        for key,val in cur.items():
            total=sum(key[:r])
            if x-total<n-sum(sizes):nxt[key]+=val
            for j in range(r):
                if key[j]<sizes[j]:
                    z=list(key);z[j]+=1;z[r+j]=(z[r+j]+x)%n
                    nxt[tuple(z)]+=val
        cur=nxt
    return cur.get(sizes+(0,)*r,0)

def compositions(n,r,B=1):
    if r==1:
        if n>=B:yield (n,)
    else:
        for i in range(B,n//r+1):
            for rest in compositions(n-i,r-1,i):yield (i,)+rest

def filtered(n,p,D):
    k=vp(n,p)
    V=vp(factorial(n),p)
    ans=Fraction(1)
    for r in range(2,min(D,n)+1):
        for sizes in compositions(n,r):
            depth=k*r+sum(vp(factorial(b-1),p) for b in sizes)-V
            assert depth>=max(k-vp(b,p)+r-2 for b in sizes)
            if depth>=D:continue
            cnt=ordered(n,sizes)
            den=1
            for b in set(sizes):den*=factorial(sizes.count(b))
            assert cnt%den==0
            W=Fraction((-1)**(n-r)*n**r,factorial(n))
            for b in sizes:W*=factorial(b-1)
            ans+=W*(cnt//den)
    return mod(ans,p**D)

for p,k in [(3,1),(3,2),(5,1),(7,1),(11,1)]:
    n=p**k
    assert direct(n,p,3)==filtered(n,p,3)
for p,k,D in [(3,2,2),(3,3,3),(5,2,2),(7,2,2),(11,2,2)]:
    lo,hi=filtered(p**(k-1),p,D),filtered(p**k,p,D)
    assert lo==hi
    assert hi%(p*p)==(4 if p==3 else 1)
    print(f"p={p}, k={k}: normalized residues both {hi} mod {p**D}")
print("Five independent Fourier-residue subset DPs and five prime-power level comparisons passed.")
