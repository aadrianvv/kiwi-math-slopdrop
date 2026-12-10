"""Independent direct cycle filter, recursive list, and skew-character count."""
from itertools import permutations
from functools import lru_cache
from math import factorial,prod

def mul(x,y):return tuple(x[i] for i in y)
def inv(x):return tuple(x.index(i) for i in range(len(x)))
def tr(n,a,b):
    p=list(range(n));p[a],p[b]=p[b],p[a]
    return tuple(p)
def cycles(x):
    unseen=set(range(len(x)))
    while unseen:
        a=min(unseen); cyc=[]
        b=a
        while b in unseen:
            unseen.remove(b);cyc.append(b);b=x[b]
        yield tuple(cyc)
def anchored(x,n):return all(sum(y<n for y in c)==1 for c in cycles(x))
def typ(x):return tuple(sorted(map(len,cycles(x)),reverse=True))

@lru_cache(None)
def cnt(p,n):
    N=len(p)
    if N==n:return int(p==tuple(range(n)))
    z=N-1;a=p.index(z)
    if a==z:return z*cnt(p[:-1],n)
    total=0
    for b in range(z):
        if b==a:continue
        ginv=mul(tr(N,b,z),tr(N,a,z))
        q=mul(p,ginv)
        assert q[-1]==z
        total+=cnt(q[:-1],n)
    return total
def solutions(p,n):
    N=len(p)
    if N==n:
        if p==tuple(range(n)):yield p,p
        return
    z=N-1;a=p.index(z)
    if a==z:pairs=((b,b) for b in range(z))
    else:pairs=((a,b) for b in range(z) if b!=a)
    for a,b in pairs:
        q=mul(p,mul(tr(N,b,z),tr(N,a,z)))
        for x,y in solutions(q[:-1],n):
            yield mul(x+(z,),tr(N,y[a],z)),mul(y+(z,),tr(N,b,z))

@lru_cache(None)
def pts(n,k):
    if n==0:return ((),)
    return tuple((i,)+p for i in range(min(n,k),0,-1) for p in pts(n-i,i))
def cells(l):return {(i,j) for i,x in enumerate(l) for j in range(x)}
def contains(l,m):return len(l)>=len(m) and all(x>=y for x,y in zip(l,m))
@lru_cache(None)
def char(l,m,c):
    if not c:return int(l==m)
    k,*cs=c;n=sum(l);box=cells(l);ans=0
    for v in pts(n-k,n-k):
        if not contains(l,v) or not contains(v,m):continue
        R=box-cells(v)
        if any((i+1,j) in R and (i,j+1) in R and (i+1,j+1) in R for i,j in R):continue
        s={min(R)}; todo=list(s)
        while todo:
            i,j=todo.pop()
            for u in [(i+1,j),(i-1,j),(i,j+1),(i,j-1)]:
                if u in R and u not in s:s.add(u);todo.append(u)
        if len(s)==k:ans+=(-1)**(len({i for i,j in R})-1)*char(v,m,tuple(cs))
    return ans
@lru_cache(None)
def character_sum(a,b):
    n,m=sum(a),sum(b);res=0
    for l in pts(n+m,n+m):
        box=cells(l)
        dim=factorial(n+m)//prod(1+sum((i,u) in box for u in range(j+1,l[i]))+sum((u,j) in box for u in range(i+1,len(l))) for i,j in box)
        for u in pts(n,n):
            if contains(l,u):
                res+=dim*prod((j-i)**2 for i,j in box-cells(u))*char(u,(),a)*char(l,u,b)
    val,r=divmod(res,factorial(n+m))
    assert not r
    return val
def direct(p,n):
    return {(x,mul(inv(x),p)) for x in permutations(range(len(p))) if anchored(x,n) and anchored(mul(inv(x),p),n)}
cases=0
for N in range(2,7):
    for n in range(1,N):
        for a in permutations(range(n)):
            for b in permutations(range(N-n)):
                p=a+tuple(i+n for i in b)
                ds=direct(p,n)
                cs=list(solutions(p,n))
                assert len(cs)==len(set(cs)) and set(cs)==ds
                assert len(ds)==cnt(p,n)==character_sum(typ(a),typ(b))
                cases+=1
p=(1,2,0,4,5,6,7,3)
n=3
answer=direct(p,n)
assert len(answer)==cnt(p,n)==character_sum((3,),(5,))
assert set(solutions(p,n))==answer
assert ((4,3,7,1,0,2,5,6),(3,5,4,0,6,7,2,1)) in answer
print(cases,"small product cases checked by all three methods.")
print("The original (123)(45678) example has",len(answer),"ordered factorizations.")
