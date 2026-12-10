"""Find the central binary cut tree of bichromatic pairs, using integer arithmetic.

Input optional text file: x y z color on each line. Coordinates must be integer
and each three rays linearly independent. Origin is the cluster center.
Without a file, run a seeded stress test.
"""
from collections import Counter
from itertools import combinations
from pathlib import Path
from sys import argv

def cross(a,b):
    return a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def tree(points,colors,indices=None):
    if indices is None:
        assert len(points)==len(colors) and len(points)%2==0
        assert all(any(cross(points[i],points[j])) for i,j in combinations(range(len(points)),2))
        assert all(dot(cross(points[i],points[j]),points[k]) for i,j,k in combinations(range(len(points)),3))
        indices=tuple(range(len(points)))
    n=len(indices)//2
    total=Counter(colors[i] for i in indices)
    assert max(total.values())<=n
    if n==1:
        return {'pair':indices}
    for i,j in combinations(indices,2):
        N=cross(points[i],points[j])
        S=[u for u in indices if dot(N,points[u])>0]
        for b in range(4):
            G=S+([i] if b&1 else [])+([j] if b&2 else [])
            if not G or len(G)==2*n or len(G)%2:
                continue
            g=len(G)//2
            c=Counter(colors[u] for u in G)
            if any(c[t]>g or total[t]-c[t]>n-g for t in total):
                continue
            H=tuple(u for u in indices if u not in G)
            return {'normal':N,'boundary':(i,j),'boundary_plus':tuple(z for z in (i,j) if z in G),
                    'plus':tree(points,colors,tuple(G)),'minus':tree(points,colors,H)}
    raise AssertionError('No valid central cut')

def stress():
    import random
    r=random.Random(59382)
    ntests=0
    for n in list(range(2,15))+[16,24,32]:
        for it in range(20):
            P=[]
            while len(P)<2*n:
                a=(r.randrange(-10**6,10**6),r.randrange(-10**6,10**6),r.randrange(-10**6,10**6))
                if it%3==0:
                    a=(a[0],a[1],abs(a[2])+1)
                if any(cross(a,b)==(0,0,0) for b in P):
                    continue
                if any(dot(cross(a,b),c)==0 for b,c in combinations(P,2)):
                    continue
                P.append(a)
            m=r.randrange(2,min(10,2*n)+1)
            c=[]
            counts=[0]*m
            for _ in P:
                j=r.choice([j for j in range(m) if counts[j]<n])
                c.append(j);counts[j]+=1
            tree(P,c)
            ntests+=1
    print('Exact successful ray partitions:',ntests)

if __name__=='__main__':
    if len(argv)==1:stress()
    else:
        rows=[s.split() for s in Path(argv[1]).read_text().splitlines() if s.strip()]
        assert all(len(s)==4 for s in rows)
        print(tree([tuple(map(int,s[:3])) for s in rows],[s[3] for s in rows]))
