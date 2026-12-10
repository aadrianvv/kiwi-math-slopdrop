"""Finite mechanical checks of the shared endpoint-pair construction.
The proof of simultaneous matchability at asymptotic scales is in the note."""
from itertools import combinations
from collections import defaultdict
from random import Random

def edge(u,v):
    return min(u,v), max(u,v)

def do_matching(left,right,R):
    partner={}
    def augment(u, seen):
        for v in right:
            if v in seen or edge(u,v) not in R:
                continue
            seen.add(v)
            if v not in partner or augment(partner[v],seen):
                partner[v]=u
                return True
        return False
    if not all(augment(u,set()) for u in left):
        return None
    return [(u,v) for v,u in partner.items()]

def four_cycle(E, vertices):
    N={v:[] for v in vertices}
    for u,v in sorted(E):
        N[u].append(v); N[v].append(u)
    center={}
    for v in vertices:
        for u,w in combinations(N[v],2):
            pair=edge(u,w)
            if pair in center:
                return (u,v,w,center[pair])
            center[pair]=v
    return None

def cycle_edges(path):
    return {edge(path[i],path[(i+1)%4]) for i in range(4)}

def run(n, E, cutoff, rng):
    X={v for v in range(n) if sum(v in e for e in E)<cutoff}
    inner={e for e in E if set(e)<=X}
    cyc=[]
    while c:=four_cycle(inner, sorted(X)):
        cyc.append(c); inner-=cycle_edges(c)
    outward=defaultdict(list)
    for u,v in sorted(E):
        if u in X and v in X: continue
        if u in X or (v not in X and rng.randrange(2)):
            u,v=v,u
        outward[u].append(v)
    trials=0
    while True:
        trials+=1
        R={e for e in combinations(range(n),2) if trials>=15 or rng.random()<.54}
        groups=defaultdict(list); odd=0
        for v,N in outward.items():
            rng.shuffle(N)
            k=len(N)//2
            match=do_matching(N[:k],N[k:2*k],R)
            if match is None: break
            odd+=len(N)%2
            for u,w in match: groups[edge(u,w)].append(v)
        else:
            break
    for (u,w), centers in groups.items():
        for i in range(0,len(centers)-1,2):
            cyc.append((u,centers[i],w,centers[i+1]))
    used=set()
    for c in cyc:
        assert len(set(c))==4
        ec=cycle_edges(c)
        assert len(ec)==4 and ec<=E and not ec&used
        used|=ec
    assert (E-used)&{e for e in E if set(e)<=X}==inner
    assert len(E-used)-len(inner)==odd+2*sum(len(l)%2 for l in groups.values())
    assert len(E-used)<=len(inner)+n+2*len(R)
    return int(any(len(l)>1 for l in groups.values())),int(R!=set(combinations(range(n),2)))

if __name__=='__main__':
    rng=Random(708581)
    cases=real_wedges=sparse=0
    for n in range(6,43):
        ALL=set(combinations(range(n),2))
        for _ in range(16):
            p=rng.random()
            red={e for e in sorted(ALL) if rng.random()<p}
            blue=ALL-red
            d=rng.randrange(1,max(2,n//2))
            low=[{v for v in range(n) if sum(v in e for e in E)<d} for E in [red,blue]]
            assert not low[0]&low[1] and min(map(len,low))<=2*d
            for E in (red,blue):
                a,b=run(n,E,d,rng); cases+=1; real_wedges+=a; sparse+=b
    print(f'{cases} valid packings; {real_wedges} used paired wedges; {sparse} used a noncomplete auxiliary graph')
