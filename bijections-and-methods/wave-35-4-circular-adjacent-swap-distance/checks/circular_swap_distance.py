"""Circular adjacent-swap distance (rotations free), with exact BFS replay."""
from collections import deque

class Fenwick:
    def __init__(self,n):
        self.a=[0]*(n+1)
    def add(self,i,delta):
        i+=1
        while i<len(self.a):
            self.a[i]+=delta
            i+=i&-i
    def before(self,i):
        acc=0
        while i:
            acc+=self.a[i]
            i-=i&-i
        return acc

def distance(p, fixed=False):
    n=len(p)
    if n<=2:
        return int(fixed and n==2 and p[0]==1)
    buckets=[[] for _ in range(n)]
    f=[]
    for i,x in enumerate(p):
        d=(x-i)%n
        buckets[d].append(i)
        f.append(i+d)
    tree=Fenwick(3*n+1)
    current=0
    for i,x in enumerate(f):
        current+=i-tree.before(x)
        tree.add(x,1)
    current+=sum(n-tree.before(x+n+1) for x in f)
    mean=sum(f[i]-i for i in range(n))//n
    need=(-mean)%n if fixed else None
    if fixed and not need:
        return current
    best=current
    for c, ids in enumerate(buckets):
        k=len(ids)
        if not k:
            continue
        if fixed and need<=k:
            return current+need*(n-2*(mean-c)-need)
        if fixed:
            need-=k
        current+=k*(n-2*(mean-c)-k)
        mean+=k
        best=min(best,current)
    return best

def slow(p):
    from itertools import combinations
    n=len(p)
    d=[(x-i)%n for i,x in enumerate(p)]
    best=n*n
    for c in set(d):
        base=[i+x+n*(x<c) for i,x in enumerate(d)]
        ids=[i for i,x in enumerate(d) if x==c]
        for k in range(len(ids)+1):
            for subset in combinations(ids,k):
                y=base.copy()
                for i in subset:
                    y[i]+=n
                best=min(best,sum(abs((y[j]-y[i])//n)
                                  for i in range(n) for j in range(i+1,n)))
    return best

def quotient_distances(n, fixed=False):
    def canonical(p):
        if fixed: return tuple(p)
        i=p.index(0)
        return tuple(p[i:]+p[:i])
    start=tuple(range(n))
    out={start:0}
    queue=deque([start])
    while queue:
        p=queue.popleft()
        for i in range(n):
            q=list(p)
            j=(i+1)%n
            q[i],q[j]=q[j],q[i]
            k=canonical(q)
            if k not in out:
                out[k]=out[p]+1
                queue.append(k)
    return out

if __name__=="__main__":
    from random import Random
    rng=Random(471)
    total=0
    for n in range(3,10):
        d=quotient_distances(n)
        assert all(distance(p)==ans for p,ans in d.items())
        total+=len(d)
        print(n,len(d),max(d.values()),flush=True)
    fixed_total=0
    for n in range(3,9):
        d=quotient_distances(n, True)
        assert all(distance(p, True)==ans for p,ans in d.items())
        fixed_total+=len(d)
        print("fixed",n,len(d),max(d.values()),flush=True)
    for n in range(3,35):
        for _ in range(20):
            p=list(range(n))
            rng.shuffle(p)
            assert distance(p)==slow(p)
    print(total,"exhaustive rotation classes,",fixed_total,"fixed-target permutations, and 640 random direct sweep comparisons passed.")

def shortest_arcs(p):
    n=len(p)
    ans=n*n
    for s in range(n):
        d=[(x+s-i)%n for i,x in enumerate(p)]
        if any(2*x==n for x in d):
            continue  # The theorem guarantees a tie-free optimal rotation.
        d=[x-n if 2*x>n else x for x in d]
        if sum(d):
            continue
        ans=min(ans,sum(abs((j+d[j]-i-d[i])//n)
                        for i in range(n) for j in range(i+1,n)))
    return ans

if __name__=="__main__":
    for n in range(3,10):
        d=quotient_distances(n)
        assert all(shortest_arcs(p)==ans for p,ans in d.items())
    print("Explicit tie-free shortest-arc method agrees on all 46232 rotation classes.")
