#!/usr/bin/env python3
"""Construct colorings by the proof's integral two-resource flow and fair detachment."""
from collections import defaultdict, deque, Counter

def flow_between_colors(q,B,C,D,E):
    U,V=min(B,E),min(C,D); R,S=B*E,C*D
    lo=[max(0,k-C) for k in q]; hi=[max(0,k-B) for k in q]
    n=len(q); sink=n+3; cap=[[0]*(n+4) for _ in range(n+4)]
    cap[0][1]=R-sum(lo);cap[0][2]=S-sum(hi)
    assert min(cap[0][1:3])>=0
    demand=cap[0][1]+cap[0][2]
    for j,k in enumerate(q,3):
        cap[1][j]=U-lo[j-3];cap[2][j]=V-hi[j-3]
        cap[j][sink]=k-hi[j-3]-lo[j-3]
        assert min(cap[1][j],cap[2][j],cap[j][sink])>=0
    value=0
    while value<demand:
        par={0:None}; Q=deque([0])
        while Q and sink not in par:
            x=Q.popleft()
            for y,v in enumerate(cap[x]):
                if v and y not in par:par[y]=x;Q.append(y)
        assert sink in par
        a=sink; amt=demand-value
        while (b:=par[a]) is not None:amt=min(amt,cap[b][a]);a=b
        a=sink
        while (b:=par[a]) is not None:cap[b][a]-=amt;cap[a][b]+=amt;a=b
        value+=amt
    return [(k-r-s,r,s) for j,k in enumerate(q,3)
            for r,s in [(lo[j-3]+cap[j][1],hi[j-3]+cap[j][2])]]

def labels(h, incid):
    # incid = (color, neighbor, edge-index). Split neighbors into degree-h bundles.
    groups=defaultdict(list)
    for c,v,j in incid:groups[v].append((c,j))
    triples=[]
    b=0
    for v in groups:
        a=groups[v];assert len(a)%h==0
        for t in range(0,len(a),h):
            triples.extend((c,b,j) for c,j in a[t:t+h]);b+=1
    colors={v:i for i,v in enumerate(sorted(set(c for c,_,_ in triples)))}
    count=max(len(colors),b)
    G=[[[] for _ in range(count)] for _ in range(count)]
    dl=[0]*count;dr=[0]*count
    for c,b,j in triples:
        t=colors[c]; G[t][b].append(j);dl[t]+=1;dr[b]+=1
    assert max(dl+dr)<=h
    a=b=0
    while a<count and b<count:
        d=min(h-dl[a],h-dr[b])
        if d:G[a][b]+= [-1]*d;dl[a]+=d;dr[b]+=d
        if dl[a]==h:a+=1
        if dr[b]==h:b+=1
    lab={}
    for l in range(h):
        right={}
        def dfs(a,seen):
            for b,edges in enumerate(G[a]):
                if edges and b not in seen:
                    seen.add(b)
                    if b not in right or dfs(right[b],seen):
                        right[b]=a;return True
            return False
        for a in range(count):assert dfs(a,set())
        for b,a in right.items():
            j=G[a][b].pop()
            if j>=0:lab[j]=l
    return lab

def color(B,C,D,E,q):
    # Group IDs: top rows 0, bottom rows 1, left cols 2, right cols 3.
    d=[B,D,C,E]
    edges=[]
    for i,(a,r,s) in enumerate(flow_between_colors(q,B,C,D,E)):
        edges += [(0,2,i)]*a+[(0,3,i)]*r+[(1,2,i)]*s
    for v,h in enumerate(d):
        inc=[(i,b if a==v else a,j) for j,(a,b,i) in enumerate(edges) if v in (a,b)]
        z=labels(h,inc)
        edges=[((v,z[j]) if a==v else a,(v,z[j]) if b==v else b,i) for j,(a,b,i) in enumerate(edges)]
    board={(a[0]*B+a[1],b[1] if b[0]==2 else C+b[1]):i+1 for a,b,i in edges}
    assert len(board)==len(edges)==B*(C+E)+D*C
    assert len({(x,z) for (x,y),z in board.items()})==len(edges)
    assert len({(y,z) for (x,y),z in board.items()})==len(edges)
    assert [Counter(board.values())[i+1] for i in range(len(q))]==q
    return [[board[(i,j)] for j in range(C+(E if i<B else 0))] for i in range(B+D)]
def dominant(B,C,D,E):
    f=[min(B*min(k,C+E)+D*min(k,C),C*min(k,B+D)+E*min(k,B),k*(B+C))
        for k in range(max(B+D,C+E)+1)]
    return [b-a for a,b in zip(f,f[1:]) if b>a]
if __name__=='__main__':
    for s in [(1,2,2,1),(4,2,5,7),(3,4,4,3),(7,8,9,8),(2,6,5,5)]:
        q=dominant(*s); b=color(*s,q)
        print('shape groups',s,'dominant profile',q)
        if sum(q)<50:print('color matrix:',b)
