from itertools import combinations
from random import Random

def subsets(S):
    S=tuple(S)
    for r in range(len(S)+1):
        for s in combinations(S,r):yield set(s)

def min_tree(E,S):
    if len(S)<2:return set()
    other=set().union(*(set(e) for e in E))-S
    for extra in subsets(other):
        V=S|extra
        a=next(iter(S)); seen={a}; forest=set(); fringe=[a]
        for x in fringe:
            for e in E:
                if x not in e:continue
                y=e[0] if x==e[1] else e[1]
                if y in V-seen:
                    seen.add(y);fringe.append(y);forest.add(e)
        if seen==V:return forest
    return None

rng=Random(6593)
checks=0
for _ in range(70):
    m=rng.randrange(4,9)
    bags=[{0,1,2}]
    adj=[set() for _ in range(m)]
    for i in range(1,m):
        p=rng.randrange(i);adj[i].add(p);adj[p].add(i)
        bags.append({i+2}|set(rng.sample(sorted(bags[p]),rng.randrange(1,len(bags[p])+1))))
    X=set(rng.sample(range(m+2),rng.randrange(2,min(m+2,6))))
    assigned=[set() for _ in bags]
    owner={}
    for i,B in enumerate(bags):
        for e in combinations(sorted(B),2): owner.setdefault(e,[]).append(i)
    for e,places in owner.items():assigned[rng.choice(places)].add(e)
    E=set(owner)
    L=len(min_tree(E,X))
    home={rng.choice([i for i,B in enumerate(bags) if x in B]) for x in X}
    reduced=[N.copy() for N in adj]
    for v in range(m):
        q=[v]
        while q:
            u=q.pop()
            if u in home or len(reduced[u])!=1:continue
            y=reduced[u].pop(); reduced[y].remove(u);q.append(y)
    core=home|{v for v in range(m) if len(reduced[v])>=3}
    todo=set(range(m))-core
    pieces={}
    while todo:
        head=todo.pop();p=[head];nb=set()
        for v in p:
            nb|=adj[v]&core
            nxt=adj[v]&todo;todo-=nxt;p.extend(nxt)
        assert 1<=len(nb)<=2
        pieces.setdefault(tuple(sorted(nb)),[]).extend(p)
    H=set().union(*(assigned[i] for i in core))
    for nb,p in pieces.items():
        interface=set().union(*(bags[i] for i in nb))
        local=set().union(*(assigned[i] for i in p))
        for Y in subsets(interface):
            F=min_tree(local,Y)
            if F is not None and len(F)<=L:H|=F
    for S in subsets(X):
        assert len(min_tree(H,S))==len(min_tree(E,S))
        checks+=1
print(f"Verified the construction on 70 tree decompositions and {checks} exact terminal subsets.")
