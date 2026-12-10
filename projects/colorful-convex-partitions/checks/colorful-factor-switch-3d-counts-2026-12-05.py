"""Finite exact arithmetic certificates. Geometric reductions are in the companion note."""
from itertools import combinations_with_replacement
from fractions import Fraction
from collections import Counter

def partitions(total, bound, count):
    if count==0:
        if total==0: yield ()
        return
    for a in range((total+count-1)//count,min(bound,total-count+1)+1):
        for suffix in partitions(total-a,a,count-1):yield (a,)+suffix

def first_factor(n, ks, pred):
    return next((p for p in ks if pred(p,n//p)),None)

def rainbow(n, ps):
    # After pair merges, only the terminal five-color palettes remain.
    arr=[a for a in partitions(3*n,n,5) if a[-1]+a[-2]>n]
    out=Counter()
    for a in arr:
        p=first_factor(n,ps,lambda p,q:sum((x-1)%q+1 for x in a)>=3*q)
        out[p]+=1
    assert None not in out
    return dict(out)

def ordinary(n, ps):
    # k>=4. Unique heavy color, three light populations below n.
    out=Counter()
    for xs in combinations_with_replacement(range(1,n),3):
        S=sum(xs)
        if S<2*n:continue
        def pred(p,q):
            h=Fraction(S,p)-q
            cap=[-(-x//h)-1 for x in xs]
            if sum(cap)<=2*p-2:return True
            assert sum(cap)==2*p-1
            return min((x-c*h for x,c in zip(xs,cap) if c),default=100)<1
        p=first_factor(n,ps,pred)
        out[p]+=1
        assert p is not None, (n,xs)
    return dict(out)

if __name__=='__main__':
    for n,ps in [(9,[3]),(12,[3]),(15,[3]),(30,[3,5])]:
        print('rainbow',n,rainbow(n,ps))
    for n,ps in [(12,[3,2]),(30,[2,3,5])]:
        print('ordinary',n,ordinary(n,ps))
