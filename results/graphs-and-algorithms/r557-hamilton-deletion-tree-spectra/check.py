"""Reproducibility check: direct matrix-tree determinants, no external packages."""
from itertools import product, combinations
from random import Random

def E(x,y):
    assert x!=y
    return tuple(sorted((x,y)))

def det(M):
    # integer Bareiss elimination; positive leading minors here
    M=[row.copy() for row in M]
    d=1
    for i in range(len(M)-1):
        p=M[i][i]
        assert p>0
        for a in range(i+1,len(M)):
            c=M[a][i]
            for b in range(i+1,len(M)):
                M[a][b]=(M[a][b]*p-c*M[i][b])//d
        d=p
    return M[-1][-1]

def check(n,bip,t,seed):
    rng=Random(seed)
    L=(n-60)//(18*t)
    m=6*t*L
    N=n//2
    sides=[list(range(N)),list(range(N,n))]
    assert L>=2
    def triple(side):
        return tuple(sides[side].pop(0) for _ in range(3))
    T=[triple(i%2) for i in range(m)]
    A,B,C=triple(0),triple(1),triple(0)
    spare=set(sides[0]+sides[1])
    U,V=T[0],T[-1]
    D=spare|set(U+V+A+B+C)
    F=set(product(range(N),range(N,n))) if bip else set(combinations(range(n),2))
    rank={}
    slots=[None]*m
    for k in range(t):
        for a in range(6):
            S=[6*(k*L+i)+a for i in range(L)]
            for i,j in enumerate(S):
                rank[T[j]]=i+1
            perm=[j for j in S if j not in (0,m-1)]
            rng.shuffle(perm)
            for j in S:
                slots[j]=T[j if j in (0,m-1) else perm.pop()]
        for a in range(3):
            for i in range(L):
                for j in range(L-i):
                    for x,y in product(T[6*(k*L+i)+a],T[6*(k*L+j)+a+3]):
                        F.remove(E(x,y))
    for x,y in [(V,A),(A,B),(B,C),(C,(V[1],V[0],V[2]))]:
        for u,v in zip(x,y):
            F.remove(E(u,v))
    special={e for e in F if set(e).issubset(D) and set(e)&spare}
    F-=special
    P={E(x,y) for x,y in zip(slots,slots[1:]) for x,y in zip(x,y)}
    assert P<=F
    G=F-P
    extra=sides[1].pop() if n%2 else None
    Q=set()
    def link(xs):
        for x,y in zip(xs,xs[1:]): Q.add(E(x,y))
    for j in range(2):
        s=sides[0].pop()
        v=sides[1].pop()
        if j==0 and extra is not None:
            if bip: link([V[j],s,extra]);link([v,U[j+1]])
            else: link([V[j],s,extra,v,U[j+1]])
        else: link([V[j],s,v,U[j+1]])
    path=[V[2]]
    for j in range(1,(n-3*m)//2-1):
        path.append((A+C)[j//2-1] if j in (2,4,6,8,10,12) else sides[0].pop())
        path.append(B[j//2-7] if j in (14,16,18) else sides[1].pop())
    link(path+[U[0]])
    assert Q<=special and not any(sides)
    H=F|Q
    assert G==H-(P|Q)
    walk=[set() for _ in range(n)]
    for i,j in P|Q:
        walk[i].add(j);walk[j].add(i)
    ends={i for i,ne in enumerate(walk) if len(ne)==1}
    assert len(ends)==(2 if n%2 and bip else 0) and all(1<=len(ne)<=2 for ne in walk)
    seen=set()
    stack=[0]
    while stack:
        i=stack.pop()
        if i not in seen: seen.add(i);stack.extend(walk[i])
    assert len(seen)==n
    M=[[0]*n for _ in range(n)]
    for x,y in G:
        M[x][x]+=1;M[y][y]+=1;M[x][y]-=1;M[y][x]-=1
    deg=tuple(M[i][i] for i in range(n))
    tau=det([row[:-1] for row in M[:-1]])
    def scalar(tr):
        return (n-N if tr[0]<N else N) if bip else n
    losses={x:sum(x in e for e in special) for x in range(n)}
    def h(tr):
        return scalar(tr)-2-losses[tr[0]]
    x=[scalar(tr)-3*(L+1-rank[tr])-(1+(i>0)+(i==m-1))-losses[tr[0]] for i,tr in enumerate(slots)]
    k,old=1,0
    for d in x: k,old=d*k-old,k
    a,b,c=h(A),h(B),h(C)
    d0=a*b*c-a-c
    beta0=(b*c-1)+(a*b-1)
    fplus,fminus=d0*k-(beta0+2)*old,d0*k-(beta0-2)*old
    assert fplus>0 and fminus>0 and tau%(fplus*fminus)==0
    old=(fminus-fplus)//4
    k=(fplus+(beta0+2)*old)//d0
    for digit in x[::-1]:
        assert digit==(k+old-1)//old
        k,old=old,digit*old-k
    assert (k,old)==(1,0)
    return H,deg,ends,tau,(fplus,fminus),tuple(x)

for n,t in [(96,1),(97,1),(114,1),(115,1),(132,2),(133,2)]:
    for b in [False,True]:
        data=[check(n,b,t,s) for s in range(3)]
        assert all(row[:3]==data[0][:3] for row in data)
        assert len({row[4] for row in data})==len({row[5] for row in data})
        print(n,t,'bipartite' if b else 'complete',len({row[5] for row in data}),'assignments',len({row[3] for row in data}),'different counts')
print('36 exact-cofactor replays passed')
