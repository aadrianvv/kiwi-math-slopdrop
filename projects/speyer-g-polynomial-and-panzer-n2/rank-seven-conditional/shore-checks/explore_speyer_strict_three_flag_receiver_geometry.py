from itertools import combinations,product
from random import Random
from collections import defaultdict, Counter
from verify_speyer_fano_triad_arbitrary_amalgam import ranks
from verify_speyer_ballot_divided_symmetrization import bits,cyc
from verify_speyer_positive_envelope import exact

edges=list(combinations(range(4),2))
def tree_orient(es):
    adj=[[] for _ in range(4)]
    for l,(i,j) in enumerate(es):
        adj[i].append((j,l,-1));adj[j].append((i,l,1))
    seen={3};todo=[3];steps=[]
    for v in todo:
        for u,l,sign in adj[v]:
            if u not in seen:
                seen.add(u);todo.append(u);steps.append((u,v,l,sign))
    return steps if len(seen)==4 else None
TREES=[(es,ts) for es in combinations(edges,3) if (ts:=tree_orient(es))]

def w3(R,z,F,G,H,details=False):
    n=len(z);E=len(R)-1
    blk=[[] for _ in range(4)]
    for j in range(n):
        X=1<<j
        blk[0 if X&F else 1 if X&G else 2 if X&H else 3].append(j)
    vals={(i,j):{z[v]-z[u] for u in blk[i] for v in blk[j]} for i,j in edges}
    got=set()
    for es,steps in TREES:
        for ds in product(*(vals[e] for e in es)):
            x=[0]*4
            for u,v,l,sgn in steps:x[u]=x[v]+sgn*ds[l]
            if x[0]>x[1]>x[2]>0:got.add(tuple(x))
    works=[]
    for x in got:
        g=defaultdict(int)
        for k,B in enumerate(blk):
            for j in B:g[z[j]+x[k]]|=1<<j
        Y=0;good=0
        for score in sorted(g,reverse=True):
            K=g[score];Z=Y|K
            if K.bit_count()>1:
                b=R[Z]-R[Y]
                coloops=sum(R[Z^p]<R[Z] for p in bits(K))
                good+=b-coloops
            Y=Z
        if good>=3:works.append(x[:3])
    return sorted(works) if details else len(works)

def problem(Q,p):
    # Three independent singleton intervals, and two rank-one,
    # three-element exterior components.
    vals=[(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0)]
    for tag in ((1,0),(0,1)):
        triples=set()
        while len(triples)<3:triples.add(tuple(Q.randrange(p) for _ in range(3)))
        vals.extend(t+tag for t in sorted(triples))
    return vals

def verify(V,p,z):
    R=ranks(V,p);E=len(R)-1
    assert R[E]==5 and all(2*k>X.bit_count() for X,k in enumerate(R) if X)
    assert all(R[X]+R[E^X]>=7 for X in range(1,E) if X.bit_count()>=2 and (E^X).bit_count()>=2)
    F,G,H=1,3,7;C=56;D=448
    a,b,c=[w3(R,z,F,G,T,details=True) for T in (H,H|C,H|D)]
    f=cyc(E,R.__getitem__)
    print('strict',V,'scores',z,'geometry',a,b,c,'g3',exact(5,9,f,3),flush=True)
    return len(a),len(b),len(c)

def showcase():
    from itertools import permutations
    V=[(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),
       (5,8,4,1,0),(6,9,9,1,0),(8,4,10,1,0),
       (1,9,6,0,1),(3,2,0,0,1),(3,7,5,0,1)]
    z=[1,13,2197,4826809,28561,169,815730721,371293,62748517]
    assert verify(V,11,z)==(1,0,0)
    V2=[(1,0,0,0,0),(0,1,0,0,0),(0,0,1,0,0),
        (4,10,6,1,0),(9,6,2,1,0),(10,4,0,1,0),
        (0,1,5,0,1),(2,2,5,0,1),(8,1,5,0,1)]
    z2=[2197,28561,4826809,62748517,371293,815730721,1,13,169]
    assert verify(V2,11,z2)==(1,0,1)
    H=7;C=56;D=448
    for v,z0,target in [(V,z,(1,2,0,2)),(V2,z2,(1,0,1,0))]:
        R=ranks(v,11);W=[0,0,0,0]
        for x,y,t in permutations(range(3)):
            F=1<<x;G=F|(1<<y)
            line=[w3(R,z0,F,G,Z) for Z in (H,H|C,H|D)]
            for j in range(3):W[j]+=line[j]
            W[3]+=line[1]*(R[G|C]==4)+line[2]*(R[G|D]==4)
        print('aggregate (sender, C, D, viable receivers)',W,flush=True)
        assert tuple(W)==target

if __name__=='__main__':
    showcase()
    Q=Random(882739);p=11;s=Counter();H=7;C=56;D=448;E=511
    for _ in range(400):
        V=problem(Q,p);R=ranks(V,p)
        if R[E]!=5 or any(2*k<=X.bit_count() for X,k in enumerate(R) if X):continue
        if any(R[X]+R[E^X]<7 for X in range(1,E) if X.bit_count()>=2 and (E^X).bit_count()>=2):continue
        for j in range(40):
            z=Q.sample([13**k for k in range(9)],9)
            a=w3(R,z,1,3,H)
            if not a:continue
            b=w3(R,z,1,3,H|C);c=w3(R,z,1,3,H|D)
            s[a,b,c]+=1
            if a>b+c:
                verify(V,p,z)
                print('obstruction',s,flush=True)
                raise SystemExit
        if sum(s.values()) and _%50==0:print(_,s,flush=True)
    print('no obstruction',s,flush=True)
