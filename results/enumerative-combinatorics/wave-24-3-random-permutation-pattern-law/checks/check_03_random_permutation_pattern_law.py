from itertools import permutations, combinations, product
from math import comb, factorial
from fractions import Fraction as F

# Verify the upper bound on one-coordinate compatible orders for small path lists.
count=0
for h,lens in ((0,(1,1,1)),(2,(1,1)),(1,(1,2)),(1,(2,2)),(3,(1,)),(0,(3,1)),(2,(1,2))):
    f={i:i for i in range(h)}
    idx=h
    for z in lens:
        for i in range(z):
            f[idx+i]=idx+i+1
        idx+=z+1
    r,c=sum(lens),len(lens)
    actual=0
    for p in permutations(range(idx)):
        dom=[x for x in p if x in f]
        images=[x for x in p if x in f.values()]
        actual+=([f[x] for x in dom]==images)
    assert actual<=factorial(h)*4**(r+c)*factorial(c)*comb(h+c,c)
    count+=factorial(idx)
# Marked disjoint supports predict the exact fraction of masks without descending swaps.
cases=canonical_count=0
for n in range(2,8):
    for pi in permutations(range(n)):
        candidates=[]
        for i,j in combinations(range(n),2):
            a,b=j-i,abs(pi[i]-pi[j])
            B=sum(1<<p for p in range(n) if i<=p<=j or min(pi[i],pi[j])<=pi[p]<=max(pi[i],pi[j]))
            if max(a,b)<=2: candidates.append((B,1<<j,a+b))
        union=0;good=True
        for B,_,m in candidates:
            if B&union or B.bit_count()!=m:good=False;break
            union|=B
        if good:
            f=F(1)
            for _,_,m in candidates:f*=1-F(1,2**m)
            assert f==F(sum(not any(mask&B==s for B,s,_ in candidates) for mask in range(1<<n)),1<<n)
            cases+=1
        if n>6:continue
        pats={}
        for k in range(n+1):
            for subset in combinations(range(n),k):
                p=tuple(sum(pi[j]<pi[i] for j in subset) for i in subset)
                pats.setdefault(p,subset)
                mask=sum(1<<i for i in subset)
                if any(mask&B==s for B,s,_ in candidates):assert pats[p]<subset
        canonical_count+=len(pats)
    for a,b in product(range(1,n),repeat=2):
        assert F(2*(n-a)*(n-b),n*(n-1))<=2
assert sum(F(1,4**i) for i in range(1,8))==F(1,3)*(1-F(1,4**7))
print(f'{count} literal coordinate orders, {cases} independent-support identities, {canonical_count} canonical pattern representatives checked')
checks=0
for h in range(250):
    for r in range(1,45):
        den=comb(h+r,r)
        num=den-comb(h+1,r)
        assert num*(h+1)<=den*r*(r-1)
        checks+=1
print(f'{checks} repeated-anchor-gap deficit bounds checked')
