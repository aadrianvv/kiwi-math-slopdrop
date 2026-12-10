"""Type-vector allocation variant; compare actual labelled graphs."""
from itertools import product,combinations
from math import comb,prod
from collections import defaultdict
from random import Random

def graph_mass(counts,W):
    n=sum(counts)
    def choices(R,k,d):
        for v in product(*(range(min(u,k)+1) for u in R)):
            if sum(v)==k:
                x=prod(comb(u,a)*W[i][d]**a for i,(u,a) in enumerate(zip(R,v)))
                if x:yield tuple(u-a for u,a in zip(R,v)),x
    def final(R,d):
        return prod(W[i][d]**u for i,u in enumerate(R))
    ans=final(counts,0)
    for h in range(1,n):
        D=defaultdict(int)
        for b in range(n-h+1):
            for R,z in choices(counts,n-h-b,0):
                D[n-h+1,0,b,0,R]+=z
        for i in range(1,h+1):
            Z=defaultdict(int)
            for (v,r,b,s,R),mag in D.items():
                for a in range(min(v,n-h,s+b),0,-1):
                    rr=r+1 if a==v else 1
                    close=r if a!=v else 0
                    ns=s+b-a
                    first=choices(R,close,h-1+v) if close else [(R,1)]
                    for Q,z in first:
                        if i==h:
                            if ns%2:continue
                            if a==1:ans+=mag*z*final(Q,h)
                            else:
                                for P,f in choices(Q,rr,h-1+a):
                                    ans+=mag*z*f*final(P,h)
                        else:
                            for bb in range(b+1):
                                for P,f in choices(Q,b-bb,i):
                                    Z[a,rr,bb,ns,P]+=mag*z*f
            D=Z
    return ans

def all_graphical(n):
    E=list(combinations(range(n),2)); S=set()
    for mask in range(1<<len(E)):
        a=[0]*n
        for i,(u,v) in enumerate(E):
            if mask>>i&1:a[u]+=1;a[v]+=1
        S.add(tuple(a))
    return S

if __name__=='__main__':
    rng=Random(830377); tests=0
    for n in range(1,7):
        S=all_graphical(n)
        for _ in range(18):
            types=tuple(rng.randrange(3) for _ in range(n))
            counts=tuple(types.count(i) for i in range(3))
            W=[[rng.randrange(4) for _ in range(n)] for _ in range(3)]
            want=sum(prod(W[t][d] for t,d in zip(types,A)) for A in S)
            assert graph_mass(counts,W)==want
            tests+=1
    print(tests,'exact comparisons with labelled graph degree vectors and three die laws')
