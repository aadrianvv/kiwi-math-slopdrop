"""Enumerate small bipartite graphs and replay the proof's exact code."""
from itertools import product,combinations
def traverse(N,S):
    S=set(S);todo=list(S)
    for x in todo:
        for y in N[x]-S:S.add(y);todo.append(y)
    return S
def code(N):
    n=len(N); V=set(range(n))
    if n==4 and sorted(map(len,N))==[1,1,2,2]:return None
    leaves={x for x in V if len(N[x])==1}
    S={y for x in leaves for y in N[x]}
    if len(V-leaves)==1:return leaves,S
    W={x for x in V-leaves-S if not N[x]&S}
    Z=set();U=set(W)
    while U:
        x=min(U); seen={x:0};todo=[x]
        for y in todo:
            for z in N[y]&W:
                if z not in seen:seen[z]=1-seen[y];todo.append(z)
        U.difference_update(seen)
        Z.update(y for y in seen if not seen[y])
    C=V-Z-{min(N[x]&leaves) for x in S}
    for x in S&C:
        if len(N[x]&C)!=1:continue
        y=next(iter(N[x]&C))
        if (N[y]&C)=={x}:
            assert y not in S and len(N[x]&leaves)==1
            C.remove(x);C.add(next(iter(N[x]&leaves)))
    return C,S|Z
count=0;bad=0;skips=0
for a in range(1,5):
    for b in range(a,5):
        if a+b<3:continue
        V=set(range(a+b));pairs=list(product(range(a),range(a,a+b)))
        for mask in range(1<<len(pairs)):
            if mask.bit_count()<a+b-1:continue
            N=[set() for _ in V]
            for i,(x,y) in enumerate(pairs):
                if mask>>i&1:N[x].add(y);N[y].add(x)
            if traverse(N,[0])!=V:continue
            if len({frozenset(N[x]) for x in V if len(N[x])>1})!=sum(len(N[x])>1 for x in V):
                skips+=1;continue
            out=code(N)
            if out is None:bad+=1;continue
            C,D=out
            assert len(C)+len(D)==len(V)
            traces={frozenset((N[x]|{x})&C) for x in V}
            assert frozenset() not in traces and len(traces)==len(V)
            assert all((N[x]|{x})&D for x in V)
            count+=1
print(f'{count} constructed identifying codes and matching-size dominating sets; {bad} labeled P4 exceptions; {skips} nonleaf-twin cases excluded')
