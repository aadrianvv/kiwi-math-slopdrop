from collections import Counter
from itertools import combinations

def edge(u,v):return tuple(sorted((u,v)))
def icosahedron():
    F=[]
    for i in range(5):
        j=(i+1)%5; J=5+j; I=5+i
        F.extend([(10,i,j),(i,j,I),(j,I,J),(11,I,J)])
    E=Counter(edge(u,v) for f in F for u,v in combinations(f,2))
    assert len(E)==30 and set(E.values())=={2}
    assert set(Counter(u for e in E for u in e).values())=={5}
    return set(E),F

for m,t in ((31,151),(32,155)):
    E,F=icosahedron()
    assert any(0 in f and 1 in f for f in F)
    E.add((0,12))
    if m==32:E.add((1,12))
    d=Counter(u for e in E for u in e)
    assert len(E)==m and sum(min(d[u],d[v]) for u,v in E)==t

def graphical(ds):
    c=[0]
    for d in ds:c.append(c[-1]+d)
    return all(c[k]<=k*(k-1)+sum(min(k,d) for d in ds[k:]) for k in range(1,len(ds)+1))

def candidates(m):
    # Independent exhaustive enumeration of degree multisets for which
    # the standard layer bound with one unit of slack is insufficient.
    # Top degree 1 needs special handling only when there are <3 vertices,
    # already excluded by 31 or 32 distinct planar edges.
    target={31:151,32:155}[m]
    def walk(left,last,r):
        if not left:
            if len(r)>=13 and len(r)<=m+1: yield r
            return
        if len(r)>=m+1 or len(r)+left<13:return
        for d in range(min(left,last),0,-1):
            if len(r)==0 and 3*d+3>35:continue
            if len(r)==1 and 3*r[0]+2*d+1>35:continue
            if len(r)==2 and 3*r[0]+2*r[1]+d>35:continue
            yield from walk(left-d,d,r+(d,))
    forbidden=[]
    count=0
    for ds in walk(2*m,2*m,()):
        if ds[0]>=len(ds) or not graphical(ds):continue
        count+=1
        low=[d for d in ds if d<=4]
        assert low and ds[1]<=6 and ds[2]<=5
        loss=0
        if len(low)>=2:
            # At least 7 for any pair; adjacency of two leaves is excluded.
            a,b=low[:2]
            loss=a*(5-a)+b*(5-b)-(min(5-a,5-b) if max(a,b)>1 else 0)
            assert loss>=7
        else:loss=low[0]*(5-low[0])
        b=5*m+max(0,ds[1]-5)-loss
        if b>target:forbidden.append(ds)
    print(m,count,'degree multisets;',forbidden)
    assert forbidden==([] if m==31 else [(5,)*12+(4,)])
for m in (31,32):candidates(m)
