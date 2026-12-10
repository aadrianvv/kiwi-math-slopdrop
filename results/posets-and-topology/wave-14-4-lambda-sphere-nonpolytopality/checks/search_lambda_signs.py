"""Exact combinatorial reconstruction and exploratory Grassmann-Pluecker sign closure."""
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations, product
import sys

def fs(xs): return frozenset(xs)

def neg(F): return fs(fs(-x for x in a) for a in F)
def cone(F,j): return fs(a|{j} for a in F)
def bd(F):
    c=Counter(a-{x} for a in F for x in a)
    assert max(c.values(),default=0)<=2
    return fs(a for a,n in c.items() if n==1)

@cache
def ball(d,n,i):
    if i<0: return fs([])
    if d%2==1 and i==(d+1)//2: return sphere(d,n)-ball(d,n,i-1)
    if d==1:
        assert i==0
        return fs([fs((-1,n))])
    return cone(ball(d-1,n-1,i),n) | cone(neg(ball(d-1,n-1,i-1)),-n)

@cache
def sphere(d,n):
    assert n>=d+1
    if d==1:
        cyc=list(range(1,n+1))+list(range(-1,-n-1,-1))
        return fs(fs((cyc[j-1],cyc[j])) for j in range(len(cyc)))
    if n==d+1:
        return fs(fs(s*j for j,s in enumerate(e,1)) for e in product((-1,1),repeat=n))
    old=sphere(d,n-1)
    F=ball(d,n-1,(d-1)//2)
    assert F|neg(F)<=old and not F&neg(F)
    return (old-F-neg(F))|cone(bd(F),n)|cone(neg(bd(F)),-n)

def link(F,x): return fs(f-x for f in F if x<=f)

def lambda_sphere(d,n):
    return link(sphere(d+2,n+2),{1,2})

def sign(aa):
    return -1 if sum(a>b for i,a in enumerate(aa) for b in aa[i+1:])%2 else 1

def oriented(F):
    F=sorted(tuple(sorted(f)) for f in F); ridges=defaultdict(list)
    for f in F:
        for i in range(len(f)):
            ridges[f[:i]+f[i+1:]].append((f,(-1)**i))
    assert set(map(len,ridges.values()))=={2}
    neighbors=defaultdict(list)
    for (a,x),(b,y) in ridges.values():
        neighbors[a].append((b,-x*y))
        neighbors[b].append((a,-x*y))
    known={F[0]:1}
    q=deque(known)
    while q:
        a=q.popleft()
        for b,t in neighbors[a]:
            if b in known: assert known[b]==known[a]*t
            else:
                known[b]=known[a]*t
                q.append(b)
    assert len(known)==len(F)
    return known

def certify(F,keep=None):
    known=oriented(F)
    V=tuple(sorted(set.union(set(),*F))); rank=len(next(iter(F)))+1
    columns=list(combinations(V,rank)); n=len(columns)
    ind={f:j for j,f in enumerate(columns)}
    p=list(range(n+1)); s=[1]*(n+1); used=0
    premises=[]
    def f(i):
        if p[i]==i: return i,1
        j,a=f(p[i]); return j,a*s[i]
    def rel(i,j):
        a,b=f(i);c,d=f(j)
        return b*d if a==c else 0
    def add(i,j,x,msg):
        nonlocal used
        a,b=f(i);c,d=f(j)
        if a==c:
            if b*d!=x:
                return False
            return None
        p[a]=c;s[a]=x*b*d
        premises.append((i,j,x,msg))
        used+=1
        return True
    for face,sg in known.items():
        if keep is not None and not keep(face): continue
        for v in V:
            if v not in face:
                args=face+(v,)
                k=ind[tuple(sorted(args))]
                t=add(k,n,sg*sign(args),('facet',face,v))
                if t is False: return True,used,('facet',face,v),premises,columns
    clauses=[]
    for I in combinations(V,rank-2):
        rem=[v for v in V if v not in I]
        def fact(a,b):
            t=I+(a,b)
            return ind[tuple(sorted(t))], sign(t)
        for a,b,c,d in combinations(rem,4):
            ts=[]
            for x,y,z,w,sg in [(a,b,c,d,1),(a,c,b,d,-1),(a,d,b,c,1)]:
                i,s1=fact(x,y);j,s2=fact(z,w)
                ts.append((i,j,sg*s1*s2))
            clauses.append(tuple(ts))
    while True:
        updated=False
        for ts in clauses:
            rr=[rel(i,j)*t for i,j,t in ts]
            for k in range(3):
                x,y=rr[(k+1)%3],rr[(k+2)%3]
                if x and x==y:
                    i,j,t=ts[k]
                    z=add(i,j,-t*x,('relation',ts,k))
                    if z is False: return True,used,('relation',ts,k),premises,columns
                    if z is True: updated=True
                    break
        if not updated: return False,used,None,premises,columns

if __name__=='__main__':
    d=int(sys.argv[1]) if len(sys.argv)>1 else 3
    for n in range(d+1,int(sys.argv[2]) if len(sys.argv)>2 else d+5):
        F=lambda_sphere(d,n)
        result=certify(F)
        print(d,n,len(F),result[:3],flush=True)
