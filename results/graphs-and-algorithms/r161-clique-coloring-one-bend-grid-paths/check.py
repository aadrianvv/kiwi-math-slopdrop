"""Enumerate variable identifications of two ordered triples and check all grid contacts."""
from collections import defaultdict
from itertools import combinations, product

def partitions(t=()):
    if len(t)==6:
        yield t
    else:
        for i in range(2+max(t,default=-1)):
            yield from partitions(t+(i,))

def verify(v,s):
    count=1+max(v)
    n=len(v)
    paths={}
    expected=set()
    def link(a,b): expected.add(frozenset((a,b)))
    for i,occ in enumerate(sorted(range(n),key=lambda j:v[j]),1):
        x=8*i
        row=4*v[occ]
        end=4*(count+s+occ//3)
        port=('port',i)
        path=('triple',occ)
        paths[port]=x-2,row,x+3,row+1
        paths[path]=x,end,8*n+2,end+1
        if i>1 and row==paths['port',i-1][1]:
            between=('between',i)
            paths[between]=x-6,row,x-1,row+1
            link(('port',i-1),between)
            link(between,port)
        prior=port
        ys=[row]+[4*(count+j) for j in range(s)]+[end]
        for j in range(s+1):
            node=('internal',i,j)
            paths[node]=x,ys[j],x+1,ys[j+1]+1
            link(prior,node)
            prior=node
        link(prior,path)
    tri=set()
    for j in [0,3]:
        for u,w in combinations(range(j,j+3),2):
            edge=frozenset((('triple',u),('triple',w)))
            tri.add(edge)
            expected.add(edge)
    cover=defaultdict(set)
    for vertex,(x,y,a,b) in paths.items():
        for h in range(x,a):cover['h',h,y].add(vertex)
        for k in range(y,b):cover['v',x,k].add(vertex)
    actual={frozenset(p) for c in cover.values() for p in combinations(c,2)}
    assert actual==expected
    adj=defaultdict(set)
    for u,w in actual:
        adj[u].add(w)
        adj[w].add(u)
    assert max(map(len,adj.values()))==3
    assert {e for e in actual if set.intersection(*(adj[u] for u in e))}==tri
    if not s:
        proper=0
        # Enumerate both colors on every forest component.
        for vals in product([0,1],repeat=count):
            colors={}
            todo=[(('triple',j),vals[v[j]]) for j in range(n)]
            while todo:
                u,b=todo.pop()
                if u in colors:
                    assert colors[u]==b
                    continue
                colors[u]=b
                todo.extend((x,1-b) for x in adj[u] if frozenset((u,x)) not in tri)
            assert len(colors)==len(paths)
            proper+=all(len({colors['triple',i] for i in range(j,j+3)})>1 for j in (0,3))
        assert proper==sum(all(len({vals[v[i]] for i in range(j,j+3)})>1 for j in (0,3)) for vals in product([0,1],repeat=count))
cases=list(partitions())
for v in cases:
    for s in (0,2,6):verify(v,s)
print(len(cases),'partitions,',3*len(cases),'grid drawings,',sum(2**(1+max(v)) for v in cases),'color assignments checked')
