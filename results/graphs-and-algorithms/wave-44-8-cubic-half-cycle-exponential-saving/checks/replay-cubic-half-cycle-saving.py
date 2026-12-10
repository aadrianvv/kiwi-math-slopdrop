"""Finite integrity checks of scheduling, 4/3 recurrence, and cycle padding."""
from itertools import combinations
from functools import lru_cache
import random

W = [0,2,3,4]  # 4 times the weight
rng=random.Random(44143882)
graph_count=state_count=paths_checked=pads_checked=0

def check(G, dosim=True):
    global graph_count,state_count,paths_checked,pads_checked
    n=len(G); k=n//2
    adj=[sum(1<<j for j in v) for v in G]
    def vertices(bits):
        while bits:
            b=bits&-bits; bits-=b
            yield b.bit_length()-1
    @lru_cache(None)
    def search(A,x,left,b):
        global state_count
        if not left: return 1
        ns=adj[x]&A
        total=0
        for u in vertices(ns):
            nextA=A^(1<<x)
            if not (b&1):
                nextA &= ~(ns ^ (1<<u))
            total+=search(nextA,u,left-1,b>>1)
        w=sum(W[(adj[i]&A).bit_count()] for i in vertices(A^(1<<x)))
        rhs=4*(1<<b.bit_count())
        assert total**4 * 3**w <= rhs**4 * 4**w,(A,x,left,b,w,total)
        state_count+=1
        return total
    if not dosim:
        return
    graph_count+=1
    allv=(1<<n)-1
    cycles=set()
    def direct(p,B):
        if len(p)==k:
            if k>=3 and (adj[p[-1]]>>p[0])&1:
                yield p
            return
        for v in vertices(adj[p[-1]]&B):
            yield from direct(p+(v,),B^(1<<v))
    for root in range(n):
        for s in G[root]:
            cnt={}
            start=allv^(1<<root)
            for path in direct((root,s),start^(1<<s)):
                available=start
                schedule=0
                chords=0
                for i,x in enumerate(path):
                    for y in path[i+2:]:
                        if (adj[x]>>y)&1 and (x,y)!=(path[0],path[-1]):
                            chords+=1
                for i,(x,u) in enumerate(zip(path[1:],path[2:])):
                    other=(adj[x]&available)^(1<<u)
                    assert (adj[x]&available)>>u&1
                    if any((other>>y)&1 for y in path[i+3:]):
                        schedule|=1<<i
                    else:
                        available&=~other
                    available^=1<<x
                assert schedule.bit_count()<=chords
                key=frozenset(tuple(sorted(e)) for e in zip(path,path[1:]+path[:1]))
                cycles.add((key,chords))
                cnt[schedule]=cnt.get(schedule,0)+1
                paths_checked+=1
            for b in range(1<<max(0,k-2)):
                assert search(start,s,max(0,k-2),b)>=cnt.get(b,0)
    # Padding fiber test on each tiny graph (component dimension upper is analytic).
    if n<=12:
        images={}
        edges=[(u,v) for u in range(n) for v in G[u] if u<v]
        for c,h in cycles:
            occ=set(v for e in c for v in e)
            outside=[e for e in edges if not occ.intersection(e)]
            admissible=0
            for b in range(1<<len(outside)):
                odd=0; p=set(c)
                for i,(u,v) in enumerate(outside):
                    if (b>>i)&1:
                        odd^=(1<<u)|(1<<v); p.add((u,v))
                if not odd:
                    p=frozenset(p)
                    images[p]=images.get(p,0)+1
                    assert images[p]<=2
                    admissible+=1; pads_checked+=1
            assert admissible>=1<<h  # n/2-cycle in the full n-point graph

def sample(n):
    while True:
        st=list(range(n))*3
        rng.shuffle(st)
        G=[set() for _ in range(n)]
        for u,v in zip(st[::2],st[1::2]):
            if u==v or v in G[u]:
                break
            G[u].add(v); G[v].add(u)
        else:
            return G

for n in [6,8,10,12,14,16]:
    for j in range(18):
        check(sample(n))

for (a,b) in [((5,2),(5,2)),((2,1),(3,1))]:
    # Validate exactly using common exponent denominator 2.
    if a==b: assert 4*3**5 < 4**5
    else: assert 9*4+27<64
assert 4**12<2**5 * 3**12
print(f'{graph_count} cubic inputs, {state_count} scheduled search states, {paths_checked} rooted cycles, {pads_checked} padding images')
