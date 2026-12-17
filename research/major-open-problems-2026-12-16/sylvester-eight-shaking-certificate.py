# Exact distinct-hinge coefficient certificate for the eight-point minimum.
# Usage: python3 sylvester-eight-shaking-certificate.py 6 [a b]
# Rows: interior count, a, b, comparisons, nonzero terms, sum, min, max.
from functools import lru_cache as cache
from itertools import combinations,combinations_with_replacement as cwr
from collections import Counter

def cert(n):
    f=n+1
    allpos=tuple(range(1,f))
    den=tuple((i,j) for i in range(f) for j in range(i+2,f+1))+((0,f),)
    @cache(None)
    def C(l,r,U,K):
        if not U:return (((),()),)
        data=[];k=K[0]
        for h,i in enumerate(U):
            if i in K[1:]:continue
            kl=tuple(j for j in K[1:] if j<i)
            kr=tuple(j for j in K[1:] if j>i)
            if len(kl)!=h:continue
            if k==0 and l==0: p=((i,r),)
            elif k==f and r==f:p=((l,i),)
            elif l<k<r:p=((l,min(i,k)),(max(i,k),r))
            else:continue
            for a,b in C(l,i,U[:h],kl):
                for c,d in C(i,r,U[h+1:],kr):
                    data.append((p+a+c,((l,r),)+b+d))
        return tuple(data)
    @cache(None)
    def B(P,Q):
        if P>Q:return B(Q,P)
        v=Counter()
        for S in combinations(allpos,len(P)):
            T=tuple(i for i in allpos if i not in S)
            for a,b in C(0,f,S,P):
                for c,d in C(0,f,T,Q):
                    factors=list(den)
                    for h in b+d:factors.remove(h)
                    v[tuple(sorted(a+c+tuple(factors)))]+=1
        return v
    def D(P,Q,a,b):
        z=Counter()
        for i in range(a+1):
            for j in range(b+1):
                z.update(B((0,)*i+P+(f,)*j,(0,)*(a-i)+Q+(f,)*(b-j)))
        return z
    bits=(len(den)+n).bit_length()
    shifts=[1<<(bits*j) for j in range(f)]
    def expand(F):
        p={0:1}
        for l,r in F:
            q={}
            for i in shifts[l:r]:
                for j,h in p.items():q[i+j]=q.get(i+j,0)+h
            p=q
        return p
    def check(P,Q,a,b):
        z=D(P,Q,a,b)
        z.subtract(D(tuple(sorted(P+Q)),(),a,b))
        common=Counter(den)
        for F,c in z.items():
            if c: common &= Counter(F)
        q={}
        for F,c in z.items():
            if c:
                for j,h in expand(tuple((Counter(F)-common).elements())).items():q[j]=q.get(j,0)+c*h
        return [h for h in q.values() if h!=0]
    for a in range(n-1):
        for b in range(a,n-1-a):
            if len(sys.argv)>2 and (a,b)!=tuple(map(int,sys.argv[2:4])):continue
            checks=mon=total=0;mn=10**100;mx=0
            for i in range(1,n-a-b):
                for P in cwr(allpos,i):
                    for Q in cwr(allpos,n-a-b-i):
                        if P>Q or len(set(P+Q)) != len(P)+len(Q):continue
                        q=check(P,Q,a,b)
                        if not q or min(q)<=0:
                            raise AssertionError((a,b,P,Q,min(q or [0])))
                        checks+=1;mon+=len(q);total+=sum(q);mn=min(mn,min(q));mx=max(mx,max(q))
            print(n,a,b,checks,mon,total,mn,mx,flush=True)
import sys
cert(int(sys.argv[1]))
