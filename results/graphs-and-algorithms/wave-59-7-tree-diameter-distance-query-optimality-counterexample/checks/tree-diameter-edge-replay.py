#!/usr/bin/env python3
"""Independent n=6 verifier: all 5-edge subsets, Floyd distances, first query 0."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import inf
import json
from pathlib import Path

n=6
edges=tuple(combinations(range(n),2))
classes=[defaultdict(int) for p in edges]
targets=[0]*len(edges)
metrics=[]
for subset in combinations(edges,n-1):
    d=[[inf]*n for _ in range(n)]
    for i in range(n):d[i][i]=0
    for i,j in subset:d[i][j]=d[j][i]=1
    for k in range(n):
        for i in range(n):
            for j in range(n):
                d[i][j]=min(d[i][j],d[i][k]+d[k][j])
    row=tuple(d[i][j] for i,j in edges)
    far=max(row)
    if far==inf: continue
    idx=len(metrics);metrics.append(row)
    for p,x in enumerate(row):
        classes[p][x]|=1<<idx
        if x==far: targets[p]|=1<<idx
assert len(metrics)==1296

@lru_cache(None)
def winning(mask,remaining):
    if any(w&mask==mask for w in targets): return True
    if remaining==0: return False
    for p in range(len(edges)):
        parts=[s for c in classes[p].values() if (s:=c&mask)]
        if len(parts)>1 and all(winning(s,remaining-1) for s in parts): return True
    return False

# Label symmetry reduces the first query to (0,1).
first=sorted(classes[0].items())
result=[(v,m.bit_count(),winning(m,5),winning(m,6)) for v,m in first]
print("first distance / compatible trees / can finish in 5 or 6 more")
for row in result:print(*row)
assert any(not lo for _,_,lo,hi in result)
assert all(hi for _,_,lo,hi in result)
assert sum(x[1] for x in result)==1296

# The upper certificate is a separately inspectable strategy, replayed directly
# per hidden tree without relying on winning() or its internals.
strategy=json.loads(Path(__file__).with_name('tree-diameter-n6-strategy.json').read_text())
max_depth=0
for distances in metrics:
    node=strategy;steps=0
    while "ask" in node:
        idx=edges.index(tuple(node["ask"]))
        node=node["answers"][str(distances[idx])]
        steps+=1
    assert distances[edges.index(tuple(node["return"]))]==max(distances)
    assert steps<=7
    max_depth=max(max_depth,steps)
print("independently replayed upper strategy, worst case",max_depth)
assert max_depth==7
print("lower replay memo states",winning.cache_info().currsize)
