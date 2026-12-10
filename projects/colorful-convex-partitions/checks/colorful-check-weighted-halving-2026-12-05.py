"""Finite exact certificates for color-feasible weighted plane halves (3D)."""
from itertools import product
from sys import argv

def sumcap(a,r):
    return sum(min(x,r) for x in a)

def vectors(c):
    return product(*(range(x+1) for x in c))

def badboxes(c,n):
    r=n//2
    for u in vectors(tuple(min(3,x) for x in c)):
        if sum(u)>3:
            continue
        choices=[(sum(t),t) for t in vectors(u)]
        for l in vectors(tuple(x-y for x,y in zip(c,u))):
            k=2*n-sum(l)
            if not 0<=k<=sum(u):
                continue
            if any(s==k and
                   sumcap([x+y for x,y in zip(l,t)],r)>=3*r and
                   sumcap([x-y-z for x,y,z in zip(c,l,t)],r)>=3*r
                   for s,t in choices):
                continue
            yield tuple(2*x-z for x,z in zip(l,c)),tuple(2*(x+y)-z for x,y,z in zip(l,u,c))

def intersects(v,box):
    lo,hi=box
    a,b,u,w=-1000,1,1000,1 # any finite breakpoint is between -4n and 4n in the runs here
    for x,l,h in zip(v,lo,hi):
        if not x:
            if l>0 or h<0:
                return False
            continue
        if x<0:
            x,l,h=-x,-h,-l
        if l*b>a*x:
            a,b=l,x
        if h*w<u*x:
            u,w=h,x
        if a*w>u*b:
            return False
    return True

def candidates(maxnorm):
    for m in range(1,maxnorm+1):
        for a,b,c in product(range(-m,m+1),repeat=3):
            d=-a-b-c
            if max(map(abs,(a,b,c,d)))==m:
                yield a,b,c,d

def profiles(n):
    for a in range(n,2*n+1):
        for b in range(1,n):
            for c in range(1,b+1):
                d=4*n-a-b-c
                if 1<=d<=c:
                    yield a,b,c,d

if __name__=='__main__':
    for n in map(int,argv[1:]):
        assert n%2==0 and 4*n<1000
        for c in profiles(n):
            bad=list(badboxes(c,n))
            v=next((v for v in candidates(6) if not any(intersects(v,p) for p in bad)),None)
            print(n,c,v,len(bad),flush=True)
