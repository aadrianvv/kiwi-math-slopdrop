"""Exact combinatorial exclusion of <=14 support lines for the planar icosahedron."""
import itertools,sys
def e(a,b):return tuple(sorted((a,b)))
# 0 is the north pole; 1..5 and 6..10 are the rings; 11 is the south pole.
G=set()
for k in range(5):
    u,v=k+1,k+6
    G.update(e(a,b) for a,b in [(0,u),(11,v),(u,(k+1)%5+1),(v,(k+1)%5+6),(u,v),(u,(k+4)%5+6)])
N=[{v for v in range(12) if e(u,v) in G} for u in range(12)]
# Orient every triangle consistently with the outer face traversed clockwise.
tri=list(t for t in itertools.combinations(range(12),3) if all(e(a,b) in G for a,b in itertools.combinations(t,2)))
assert len(tri)==20
cyc=lambda t: list(zip(t,t[1:]+t[:1]))
faces={(0,1,2):(0,2,1)}
while len(faces)<len(tri):
    before=len(faces)
    for t in tri:
        if t in faces:continue
        for oo in list(faces.values()):
            shared=set(oo)&set(t)
            if len(shared)==2:
                a,b=next((a,b) for a,b in cyc(oo) if a in shared and b in shared)
                c=next(x for x in t if x not in shared)
                faces[t]=(b,a,c)
                break
    assert len(faces)>before
nxt=[{} for _ in N]
for T in faces.values():
    for k in range(3):
        v,a,b=T[k],T[(k+1)%3],T[(k+2)%3]
        assert a not in nxt[v]
        nxt[v][a]=b
order={}
for v in range(12):
    seq=[min(N[v])]
    for _ in range(4):seq.append(nxt[v][seq[-1]])
    assert set(seq)==N[v] and nxt[v][seq[-1]]==seq[0]
    order[v]=seq
spokes=[]
for v in range(3):
    u=(v+1)%3; row=[]
    for _ in range(3):
        u=nxt[v][u];row.append(u)
    assert nxt[v][u]==(v+2)%3
    spokes.append(row)
assert spokes==[[5,4,3],[6,10,5],[3,7,6]]
fixed={(v,u):3*u+j for u in range(3) for j,v in enumerate(spokes[u])}
need={v:{fixed[v,u] for u in N[v] if u<3} for v in range(3,12)}
assert len(fixed)==9 and all(e(u,v) in G for v,u in fixed)
extras=int(sys.argv[1]) if len(sys.argv)>1 else 1
V=tuple(range(3,12))
domain={}
for v in V:
    choices=[]
    for a,b,c in itertools.product(range(-1,3),repeat=3):
        base={3*j+x for j,x in enumerate((a,b,c)) if x>=0}
        for bits in range(1<<extras):
            L=base|{j+9 for j in range(extras) if bits>>j&1}
            if 3<=len(L)<=5 and need[v]<=L:choices.append(frozenset(L))
    domain[v]=choices
D={}
# The six available pencil directions about an inside point are
# A-toward, C-away, B-toward, A-away, C-toward, B-away.
position={(0,1):0,(2,0):1,(1,1):2,(0,0):3,(2,1):4,(1,0):5}
def radial_consistent():
    allowed={}
    for v in V:
        pairs=[]
        for u in order[v]:
            if u<3: color=fixed[v,u]
            else: color,=D[v]&D[u]
            pairs.append((u,color))
        L=[]
        for signs in itertools.product((0,1),repeat=5):
            if any(u<3 and not s for (u,_),s in zip(pairs,signs)):continue
            if len(set((c,s) for (_,c),s in zip(pairs,signs)))<5:continue
            ranks=[position[c//3,s] for (_,c),s in zip(pairs,signs) if c<9]
            if len(ranks)>1 and sum((b-a)%6 for a,b in zip(ranks,ranks[1:]+ranks[:1]))!=6:continue
            L.append({u:s for (u,_),s in zip(pairs,signs)})
        if not L:return False
        allowed[v]=L
    return True  # Nonempty local direction sets at all nine vertices.

def local(v,final=False):
    pos={}
    for i,u in enumerate(order[v]):
        if u<3:c=fixed[v,u]
        elif u in D:
            meet=D[v]&D[u]
            if len(meet)!=1:return False
            c=next(iter(meet))
        else:continue
        pos.setdefault(c,[]).append(i)
    for ps in pos.values():
        if len(ps)>2:return False
        if len(ps)==2 and ps[1]-ps[0] in (1,4):return False
    for a,b in itertools.combinations((p for p in pos.values() if len(p)==2),2):
        if (a[0]<b[0]<a[1])==(a[0]<b[1]<a[1]): return False
    return not final or set(pos)==D[v]
def fitting(v,L):
    for u,M in D.items():
        inter=len(M&L)
        if inter>1 or (u in N[v] and inter!=1):return False
    D[v]=L
    ok=local(v) and all(local(u) for u in N[v] if u in D)
    del D[v]
    return ok

def positive_control():
    from pathlib import Path
    from runpy import run_path
    R=run_path(str(Path(__file__).with_name('icosahedron-fifteen-witness-replay.py')))
    P=R['P']
    def supp(a,b):
        l=R['cross']((*P[a],1),(*P[b],1))
        first=next(x for x in l if x)
        return tuple(x/first for x in l)
    boundaries={supp(a,b) for a,b in [(0,1),(1,2),(0,2)]}
    ordered=[supp(a,v) for a in range(3) for v in spokes[a]]
    extra=sorted(R['lines']-boundaries-set(ordered))
    assert len(ordered)==9 and len(extra)==3
    L=ordered+extra
    for v in V:D[v]=frozenset(L.index(supp(v,u)) for u in N[v])
    assert all(3<=len(D[v])<=5 and need[v]<=D[v] for v in V)
    assert all(len(D[v]&D[u])<=1 for v,u in itertools.combinations(V,2))
    assert all(local(v,True) for v in V) and radial_consistent()
    D.clear()
    print('Positive control: the exact fifteen-line witness passes the incidence and radial-order filters.')
positive_control()

raw_count=0
visits=0
def recurse():
    global visits,raw_count
    visits+=1
    if len(D)==9:
        if not all(local(u,True) for u in V):return 0
        raw_count+=1
        return int(radial_consistent())
    best=None
    for v in V:
        if v not in D:
            C=[L for L in domain[v] if fitting(v,L)]
            if not C:return 0
            if best is None or len(C)<len(best[1]):best=(v,C)
    v,C=best;s=0
    for L in C:
        D[v]=L
        s+=recurse()
        del D[v]
    return s
count=recurse()
if extras==1:assert (raw_count,count)==(0,0)
if extras==2:assert (raw_count,count)==(432,0)
print(f'extra lines={extras}; states={visits}; candidates before radial rotation={raw_count}; survivors={count}')
