#!/usr/bin/env python3
"""Replay finite bases, cyclic splices, and exact small-width cases."""
from itertools import combinations
from check_king_fold import literal

BASE={
15:[1,0,0,8,8,0,0,1,0,0,8,0,0,1,1],
16:[1,1,1,0,0,8,0,0,1,0,0,8,0,0,1,1],
17:[8,0,0,1,0,0,8,0,0,1,0,0,8,0,0,1,1],
18:[8,0,0,1,1,0,0,8,0,0,1,0,0,8,0,0,1,1],
19:[1,2,8,0,0,1,0,0,8,0,0,1,0,0,8,0,0,1,1],
20:[1,0,0,8,0,0,1,0,0,8,0,0,1,0,0,8,0,0,1,1],
}
def landmarks(s):
    return [(x,y) for x,v in enumerate(s) for y in range(4) if v>>y&1]
def expected(n):
    return n//3+(3 if n%3==1 else 2)
def profile_count(z):
    seen=set()
    for y in range(4):
        h=[0,0,0]
        for x,m in enumerate(z):
            for r in range(4):
                d=max(abs(x-2),abs(r-y))
                if d<3 and m>>r&1:h[d]+=1
        seen.add(tuple(h))
    return len(seen)
def check_local(s):
    aug=[0,0]+s+[0,0]
    return all(profile_count(aug[x:x+5])==4 for x in range(len(s)))
def motif(s):
    # Find a four-mask transfer state in the base word that lies on the
    # alternating 0,0,8,0,0,1 cycle, away from the boundary mismatches.
    motif=[0,0,8,0,0,1]
    depth=next(i for i in range(len(s)//2) if s[i].bit_count()!=s[-1-i].bit_count())
    assert len(s)-1-depth-(len(s)-2)//2>=4
    for i in range(depth+4,len(s)-depth-1):
        for j in range(len(motif)):
            cyc=(motif[j:]+motif[:j])*2
            if s[i-4:i]==cyc[:4]:
                assert all(profile_count(cyc[x:x+5])==4 for x in range(6))
                return i,cyc[4:10]
    raise AssertionError(('no splice',s))
for n,p in BASE.items():
    i,q=motif(p)
    assert check_local(p) and literal(4,n,landmarks(p))
    assert len(landmarks(p))==expected(n)
    assert sum(a.bit_count() for a in q)==2
    for k in range(1,6):
        w=p[:i]+q*k+p[i:]
        assert check_local(w) and literal(4,len(w),landmarks(w))
        assert len(landmarks(w))==expected(len(w))
    print('base',n,'cut',i,'cycle continuation',q)
print('All six upper regimes verified with repeatable splice.')

# Independent direct small-width enumeration (no local predicates needed).
for n,target in [(4,6),(5,5),(6,5),(7,5),(8,5)]:
    cells=[(x,y) for x in range(n) for y in range(4)]
    D=[[max(abs(x-a),abs(y-b)) for a,b in cells] for x,y in cells]
    def resolves(ii):
        ss=set()
        for ds in D:
            h=sum(1<<(3*ds[i]) for i in ii)
            if h in ss:return False
            ss.add(h)
        return True
    for k in range(1,target):
        assert not any(resolves(S) for S in combinations(range(len(cells)),k))
    S=next(S for S in combinations(range(len(cells)),target) if resolves(S))
    assert literal(4,n,[cells[i] for i in S])
    print('short exact',n,target)
small={
9:[1,0,0,8,8,0,0,1,1],
10:[8,0,0,1,2,8,0,0,1,1],
11:[8,0,0,1,0,0,8,0,0,1,1],
12:[8,0,0,1,1,0,0,8,0,0,1,1],
13:[1,2,8,0,0,1,0,0,8,0,0,1,1],
14:[1,0,0,8,0,0,1,0,0,8,0,0,1,1],
}
for n,p in small.items():
    assert len(p)==n and len(landmarks(p))==expected(n) and literal(4,n,landmarks(p))
    print('short witness',n,expected(n))
