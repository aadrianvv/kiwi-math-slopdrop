"""Verify the obstruction certificates and test bounded weights on their hereditary sets."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import re

def read_graph(file):
    rows = []
    for line in file.read_text().splitlines():
        if re.match(r'^\| \d', line):
            a, b, flow, cost = [part.strip() for part in line.split('|')[1:5]]
            pair = tuple(map(int, a.split('→') if '→' in a else a))
            rows.append((pair, int(b), flow, int(cost)))
    edges = [e for e, *_ in rows]
    vertices = {v for e in edges for v in e}
    neighbors = {v: {u for e in edges if v in e for u in e if u != v} for v in vertices}
    assert len({frozenset(e) for e in edges}) == len(edges)
    for (x,y), scale, raw, cost in rows:
        net = dict.fromkeys(vertices, 0)
        if '→' in raw:
            moves = [tuple(map(int, re.split('→| × ', f))) for f in raw.split(', ')]
        else:
            values = list(map(int,raw.replace('−','-').split(', ')))
            assert len(values)==len(edges)
            moves = [(a,b,m) for (a,b),m in zip(edges,values)]
        assert sum(abs(m) for a,b,m in moves) == cost <= scale
        for a,b,m in moves:
            assert b in neighbors[a]
            net[a] += m
            net[b] -= m
        def lazy(a,z):
            return Fraction(a == z,2)+Fraction(z in neighbors[a],2*len(neighbors[a]))
        assert all(net[z]==scale*(lazy(x,z)-lazy(y,z)) for z in vertices)
    return neighbors, edges

def feasible(vertices, arrows, deg, bound):
    outward = {u:[v for a,v in arrows if a==u] for u in vertices}
    parents = {v:[u for u,b in arrows if b==v] for v in vertices}
    drift = {}
    inbound = dict.fromkeys(vertices,0)

    def visit(i):
        if i==len(vertices):
            return True
        u=vertices[i]
        for weights in product(range(1,bound+1),repeat=len(outward[u])):
            drift[u] = sum(weights)-inbound[u]
            if any(drift[x]*deg[u] < drift[u]*deg[x] for x in parents[u]):
                continue
            for v,w in zip(outward[u],weights):
                inbound[v]+=w
            if visit(i+1):
                return True
            for v,w in zip(outward[u],weights):
                inbound[v]-=w
        return False

    return visit(0)

def test(file):
    adj, edges = read_graph(file)
    deg = {v:len(n) for v,n in adj.items()}
    histogram = {}
    for root in adj:
        level = {root:0}
        queue = [root]
        for u in queue:
            for v in sorted(adj[u]):
                if v not in level:
                    queue.append(v)
                    level[v]=level[u]+1
        assert len(queue)==len(adj)
        arcs = [(x,y) for x in adj for y in adj[x] if level[y]==level[x]+1]
        if (len(adj), root) in [(7, 6), (11, 0)]:
            def drift(u, active):
                return Fraction(sum(1 for x,y in arcs if x==u and y in active)
                                - sum(1 for x,y in arcs if y==u),deg[u])
            keep = {u for u in adj if drift(u,adj)>=0}
            if len(adj)==7:
                assert keep=={0,1,2,3,6}
                assert (1,0) in arcs and drift(1,keep)==0<drift(0,keep)
            else:
                assert keep=={0,1,2,3,5,6,9}
                assert (3,5) in arcs and drift(3,adj)==drift(5,adj)
                assert drift(3,keep)<0==drift(5,keep)
        for mask in range(1,1<<len(queue)):
            if not (mask>>root)&1:
                continue
            active = [u for u in queue if (mask>>u)&1]
            if any(y in active and x not in active for x,y in arcs):
                continue
            arrows = [(x,y) for x,y in arcs if y in active]
            for k in range(1,10):
                if feasible(active,arrows,deg,k):
                    histogram[k]=histogram.get(k,0)+1
                    break
            else:
                raise RuntimeError((root,active))
    print(file.name, len(edges),'flow certificates verified. Minimum weight caps:',histogram)

if __name__=='__main__':
    for name in ['triangle-obstruction.md','flat-obstruction.md']:
        test(Path(__file__).parent / 'lit' / name)
