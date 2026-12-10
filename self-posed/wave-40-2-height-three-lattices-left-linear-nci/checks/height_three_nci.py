from itertools import combinations
def check(m,groups):
    # Token 0 is bottom; 1..m are coatom/private combined tokens;
    # after that come the shared atoms. Separating private tokens is inert.
    A=len(groups)
    H=[{m+1+i for i,g in enumerate(groups) if j in g} for j in range(m)]
    B=1;atoms=set(range(m+1,m+1+A)); state=set();moves=0
    def add(S):
        nonlocal moves
        assert not state&S
        state.update(S);moves+=1
    def sub(S):
        nonlocal moves
        assert S<=state
        state.difference_update(S);moves+=1
    def leaf(j):return {0,j+1}|H[j]
    def atom(x):return {0,x}
    w=[len(S)-1 for S in H]
    if sum(w)!=A-1:
        for j in range(m):
            for x in sorted(state&H[j]):
                if 0 not in state:add({0})
                sub(atom(x))
            if 0 in state:sub({0})
            add(leaf(j))
        for x in sorted(atoms-state):
            if 0 in state:sub({0})
            add(atom(x))
        if 0 not in state:add({0})
    elif A==0:
        assert m==1
        add(leaf(0))
    else:
        pos=[j for j in range(m) if w[j]>=0];neg=[j for j in range(m) if w[j]<0]
        order=[];s=0
        for j in pos:
            while s+w[j]>A-1:
                order.append(neg.pop());s-=1
                assert s>=0
            order.append(j);s+=w[j]
        order+=neg
        assert len(order)==len(set(order))==m
        for k,j in enumerate(order):
            while state&H[j]:
                x=next(iter(state&H[j]))
                y=next(iter(atoms-state-H[j]))
                add(atom(y));sub(atom(x))
            add(leaf(j))
            if k+1<m:sub(atom(next(iter(state&atoms))))
    assert state==set(range(m+A+1))
    return moves

count=0;z=0
for m in range(1,7):
    G=[(set(a),set(combinations(a,2))) for r in range(2,m+1) for a in combinations(range(m),r)]
    def rec(k,Q,L):
        global count,z
        z+=check(m,L);count+=1
        for j in range(k,len(G)):
            s,p=G[j]
            if not (p&Q):rec(j+1,Q|p,L+[s])
    rec(0,set(),[])
print(count,'small distinct linear incidence families replayed;',z,'legal leaf moves')
