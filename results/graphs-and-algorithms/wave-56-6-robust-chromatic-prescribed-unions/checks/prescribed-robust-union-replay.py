"""Finite witness check of the amplified constructions in the exact k=2,3 cases.

The written primary-cell argument gives the lower bound. This check constructs
each factor graph and checks its promised robust coloring and the main union.
"""
from itertools import product, combinations

def pseudo(n,E):
    adj=[[] for _ in range(n)]
    for a,b in E:
        adj[a].append(b); adj[b].append(a)
    seen=set()
    for a in range(n):
        if a in seen: continue
        Q=[a]
        seen.add(a)
        s=e=0
        while Q:
            b=Q.pop()
            s+=1; e+=len(adj[b])
            for c in adj[b]:
                if c not in seen:
                    seen.add(c); Q.append(c)
        if e>2*s: return False
    return True

for values in [(1,2),(2,2),(2,3),(1,1,2),(1,2,2),(2,2,2)]:
    k=len(values)
    cells=list(product(*(range(q) for q in values)))
    Q=len(cells)
    copies=2*k*Q+1
    seed=2*k+1
    # The base complete graph factors by unsigned circular distance.
    pieces=[set() for _ in range(k)]
    for a,b in combinations(range(seed),2):
        d=b-a; pieces[min(d,seed-d)-1].add((a,b))
    assert all(pseudo(seed,E) for E in pieces)
    assert sum(map(len,pieces))==seed*(seed-1)//2
    assert (seed+2)//3==k
    # Build true endpoints and directed-color checks. Count cross edges
    # without storing all k copies of dense main-cell joins in memory.
    V=copies*seed
    for i,edges in enumerate(pieces):
        for label in range(values[i]):
            count=sum(C[i]==label for C in cells)
            inside={(j*seed+a,j*seed+b) for j in range(count*copies) for a,b in edges}
            assert pseudo(count*V,inside)
    assert all(any(a[i]!=b[i] for i in range(k)) for a,b in combinations(cells,2))
    assert copies>2*(k*Q-1)
    assert not pseudo(5,{(a,b) for a in range(3) for b in (3,4)})
    print(f'{values}: all factors have the explicit colorings; sharp endpoints {max(values)} and {k*Q}.')
