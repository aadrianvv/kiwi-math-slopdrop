#!/usr/bin/env python3
"""Sanity check (verification campaign, 2026-12): brute-force local multiset
dimension of every bare theta graph with branch lengths a <= b <= c <= N
(b >= 2), by BFS distances and exhaustive landmark sets of size 1, 2, 3,
compared with the closed form of PROOF.md. Usage: python3 brute_bare_theta.py [N]
(default 18, under 1 s)."""
import itertools,collections,sys
def theta(a,b,c):
    adj=collections.defaultdict(set);n=2
    def e(x,y):adj[x].add(y);adj[y].add(x)
    for L in (a,b,c):
        prev=0
        for k in range(1,L):
            e(prev,n);prev=n;n+=1
        e(prev,1)
    return n,adj
def bfs(adj,s,n):
    d=[-1]*n;d[s]=0;q=[s]
    for x in q:
        for y in adj[x]:
            if d[y]<0:d[y]=d[x]+1;q.append(y)
    return d
def lmdim(a,b,c):
    n,adj=theta(a,b,c);D=[bfs(adj,s,n) for s in range(n)]
    edges=[(x,y) for x in range(n) for y in adj[x] if x<y]
    bip=all((D[0][x]-D[0][y])%2 for x,y in edges)
    if bip:return 1
    for k in (2,3):
        for S in itertools.combinations(range(n),k):
            if all(sorted(D[s][x] for s in S)!=sorted(D[s][y] for s in S) for x,y in edges):return k
    return 4
def formula(a,b,c):
    if (a-b)%2==0 and (a-c)%2==0:return 1
    if (a==b and (c-a)%2==1) or (b==c==a+1):return 3
    return 2
N=int(sys.argv[1]) if len(sys.argv)>1 else 18;bad=0;cnt=collections.Counter()
for a in range(1,N+1):
  for b in range(max(a,2),N+1):
    for c in range(b,N+1):
      v=lmdim(a,b,c);cnt[v]+=1
      if v!=formula(a,b,c):bad+=1;print('MISMATCH',a,b,c,v,formula(a,b,c))
print('max length',N,'thetas',sum(cnt.values()),'values',dict(cnt),'mismatches',bad)
