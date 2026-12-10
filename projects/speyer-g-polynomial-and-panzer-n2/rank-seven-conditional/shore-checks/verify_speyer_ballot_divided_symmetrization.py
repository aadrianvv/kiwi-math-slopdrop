from functools import lru_cache
from collections import Counter
import itertools,random
from search_speyer_single_free_diagonal import rank
from verify_speyer_half_imbalance_receiver import cyc,components,bits
from verify_speyer_omega_boundary import one

def coeff(R,n,i,table=False):
    E=(1<<n)-1;r=R[E];c=n-r
    totals=Counter(); kk=len(components(E,lambda X:R[X]))
    for seq in itertools.permutations(range(n)):
        base=[]; nb=[]; rr=0; F=0
        for a in seq:
            F|=1<<a
            rr0=R[F]
            (base if rr0>rr else nb).append(a)
            rr=rr0
        assert seq[-1] in nb
        nb.remove(seq[-1])
        W=sum(a<b for a,b in zip(seq,seq[1:]))
        w0=(-1)**(kk-1+c+i-1+W)
        for B0 in itertools.combinations(base,i):
            for U in itertools.combinations(nb,i-1):
                s=0;word=[]
                for a,b in zip(seq,seq[1:]):
                    v=(a in U)-(a in B0)
                    if v:word.append(v)
                    s+=v
                    if (s>=0)!=(a>b):break
                else:
                    a=seq[-1]
                    v=(a in U)-(a in B0)
                    if v:word.append(v)
                    totals[tuple(word)]+=w0
    return totals if table else sum(totals.values())
def check(R,n):
    E=(1<<n)-1;r=R[E]
    if any(R[E^p]<r or not R[p] for p in bits(E)):return False
    fs=cyc(E,lambda X:R[X])
    comps=len(components(E,lambda X:R[X]))
    for i in range(1,min(r,n-r)+1):
        a=coeff(R,n,i)
        b=(-1)**(comps-1)*one(r,n,fs,i)
        assert a==b,(R,n,i,a,b)
    return True
if __name__=='__main__':
    rng=random.Random(44);nchecks=0
    for n in range(3,8):
        for r in range(1,min(n-1,4)):
            R=[min(x.bit_count(),r) for x in range(1<<n)]
            nchecks+=check(R,n)
            for _ in range(4):
                V=rng.choices(range(1,2**r),k=n)
                R=[rank([V[e.bit_length()-1] for e in bits(X)]) for X in range(1<<n)]
                nchecks+=check(R,n)
    print('ballot localization',nchecks,'exact matroids',flush=True)
