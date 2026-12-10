from itertools import combinations
from functools import lru_cache

def search(n):
    k=(n+1)//3
    assert n==3*k-1 and n%2==1
    V=set(range(n))
    F=lambda a,b:k <= (a-b)%n <= 2*k-1
    assert all(not (F(a,b) and F(b,c) and F(c,a)) for a,b,c in combinations(V,3))
    @lru_cache(None)
    def pm(left):
        if not left:
            return ()
        a=min(left)
        for b in sorted(left-{a}):
            if F(a,b):
                rest=pm(left-{a,b})
                if rest is not None:
                    return ((a,b),)+rest
        return None
    d={z for z in V if F(0,z)}
    NG=V-d-{0}
    bad=[]
    for a,b in combinations(sorted(NG),2):
        if F(a,b):
            m=pm(frozenset(V-{0,a,b}))
            if m is None:bad.append((a,b))
            if n==11: print('pair',a,b,m)
    for x in sorted(NG):
        candidates=[(y,pm(frozenset(V-{0,x,y}))) for y in sorted(d) if F(x,y)]
        good=next(((y,m) for y,m in candidates if m is not None),None)
        if good is None:bad.append((x,))
        if n==11: print('single',x,good)
    assert pm(frozenset(V-{0})) is not None
    print(n,bad)
    if n<=23:
        triples=[X for X in combinations(sorted(V-{0}),2) if pm(frozenset(V-{0,*X})) is None]
        print('bad triples through 0:',len(triples),triples[:12])
for n in (11,17,23):
    search(n)

def constructive(n, deleted):
    a=sorted(deleted)
    pieces=[[i%n for i in range(u+1,v)] for u,v in zip(a,a[1:]+[a[0]+n])]
    odd=[j for j in range(3) if len(pieces[j])%2]
    special=[]
    if odd:
        start=next(j for j in odd if (j+1)%3 in odd)
        p,q=pieces[start],pieces[(start+1)%3]
        if len(p)>=3:
            special.append((p.pop(-3),q.pop(0)))
        elif len(q)>=3:
            special.append((p.pop(),q.pop(2)))
        else:
            c=(p[0]-1)%n
            return [((1+c)%n,(5+c)%n),((3+c)%n,(10+c)%n)]+[
                ((i+c)%n,(i+1+c)%n) for i in (*range(6,10,2),*range(11,n,2))]
    return special+[pair for P in pieces for pair in zip(P[::2],P[1::2])]

total=0
for n in range(11,102,6):
    for a,b in combinations(range(1,n),2):
        deleted={0,a,b}
        M=constructive(n,deleted)
        assert sorted(v for q in M for v in q)==[i for i in range(n) if i not in deleted]
        assert all((u-v)%n%3==1 for u,v in M)
        total+=1
print(total,'direct 3-deletion perfect-matching witnesses up to order 101.')
