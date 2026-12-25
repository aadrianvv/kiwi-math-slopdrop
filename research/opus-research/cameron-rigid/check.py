"""AI-generated. Small sanity checks for PROOF.md (standard library only).  python3 -I check.py
1. (Q;rho): weak homogeneity facts on k-sets, k<=6.
2. Rigidity of tournament + D-relation + choice of a point in each triple, n<=6, all trees, random T and c.
3. The 5-point structure of Theorem 3.
4. The transitivity/monotonicity equivalences for the independence relation of section 4.4.
"""
import itertools as it, random
random.seed(1)

# ---------- 1
def rho(x,y,z): return len({x,y,z})==3 and x<z and y<z
for k in range(2,7):
    S=range(k); p=[1,0]+list(range(2,k))
    assert all(rho(x,y,z)==rho(p[x],p[y],p[z]) for x in S for y in S for z in S)
print("1 ok: swapping the two least points preserves rho on k-sets, k=2..6")

# ---------- cubic trees: adjacency dict; leaves are 0..n-1, inner vertices are strings
def attach(tr,e,z,name):
    u,v=e; t={a:set(b) for a,b in tr.items()}
    t[u].remove(v); t[v].remove(u); t[name]={u,v,z}; t[u].add(name); t[v].add(name); t[z]={name}
    return t
def edges(t): return [(u,v) for u in t for v in t[u] if str(u)<str(v)]
def trees(n):
    L=[{0:{1},1:{0}}]
    for z in range(2,n): L=[attach(t,e,z,"n%d"%z) for t in L for e in edges(t)]
    return L
def rtree(pts):
    t={pts[0]:{pts[1]},pts[1]:{pts[0]}}
    for i,z in enumerate(pts[2:]): t=attach(t,random.choice(edges(t)),z,"n%d"%i)
    return t
def path(t,x,y):
    st=[(x,[x])]; seen={x}
    while st:
        u,p=st.pop()
        if u==y: return p
        for w in t[u]:
            if w not in seen: seen.add(w); st.append((w,p+[w]))
def Drel(t,n):
    P={(x,y):set(path(t,x,y)) for x in range(n) for y in range(n) if x!=y}
    return {q for q in it.permutations(range(n),4) if not P[q[0],q[1]]&P[q[2],q[3]]}
def autos(n,D,c):
    return [p for p in it.permutations(range(n))
            if all(c[frozenset(p[i] for i in S)]==p[c[S]] for S in c)
            and all(tuple(p[i] for i in q) in D for q in D)]
def rc(pts): return {frozenset(S):random.choice(S) for k in (2,3) for S in it.combinations(pts,k)}

# ---------- 2
m=0
for n in range(2,7):
    for t in trees(n):
        D=Drel(t,n)
        for _ in range(20 if n<6 else 3):
            assert len(autos(n,D,rc(range(n))))==1; m+=1
print("2 ok: %d structures, all rigid"%m)

# ---------- 3
c={}
for S in ((0,1),(0,2),(0,1,2),(0,1,3)):
    for r in range(5): c[frozenset((x+r)%5 for x in S)]=r
assert len(c)==20
rot=lambda x:(x+1)%5
assert all(c[frozenset(map(rot,S))]==rot(c[S]) for S in c)
assert len(autos(5,set(),c))==5
assert all(len(autos(5,Drel(t,5),c))==1 for t in trees(5))
print("3 ok: (T,c) on Z_5 has 5 automorphisms; with any of the %d D-relations it has 1"%len(trees(5)))

# ---------- 4   base always contains 'a','b' (= a, a'); edges are oriented towards 'b'
def height(t,X):
    """for z not in X: (edge of tree(X) on which z is attached, position from the bottom)"""
    sub=set()
    for x,y in it.combinations(X,2): sub|=set(path(t,x,y))
    deg={u:len(t[u]&sub) for u in sub}; res={}
    for z in t:
        if isinstance(z,int) and z not in X:
            p=path(t,z,'b'); q=next(u for u in p if u in sub)
            assert deg[q]==2
            up=path(t,q,'b'); top=next(u for u in up[1:] if deg[u]!=2)
            res[z]=(top, -up.index(top))   # the edge is determined by its top end and its bottom end
            # bottom end:
            u,prev=q,up[1]
            while deg[u]==2: u,prev=next(w for w in t[u]&sub if w!=prev),u
            res[z]=((u,top),-up.index(top))
    return res
def treeind(t,A,B,C):
    B=B|{'a','b'}
    if not A&C<=B: return False
    h=height(t,B)
    return all(h[x][0]!=h[y][0] or h[x][1]<h[y][1] for x in A-B for y in C-B)
def impose(c,A,B,C):
    B=B|{'a','b'}
    for S in sorted(c,key=len):
        if S&(A-B) and S&(C-B) and S<=A|B|C:
            I=S&(A|B); c[S]=c[I] if len(I)>1 else next(iter(I))
def cind(c,A,B,C):
    B=B|{'a','b'}
    for S in c:
        if S&(A-B) and S&(C-B) and S<=A|B|C:
            I=S&(A|B)
            if c[S]!=(c[I] if len(I)>1 else next(iter(I))): return False
    return True
cnt=[0,0,0]
for _ in range(60000):
    n=random.randint(3,6); pts=['a','b']+list(range(n)); random.shuffle(pts); t=rtree(pts)
    lab=[random.choice("ABCD") for _ in range(n)]
    A,B,C,D=({i for i in range(n) if lab[i]==l} for l in "ABCD")
    l=treeind(t,A,B,C|D); r=treeind(t,A,B,C) and treeind(t,A,B|C,D); assert l==r
    l2=treeind(t,A|D,B,C); r2=treeind(t,A,B,C) and treeind(t,D,A|B,C); assert l2==r2
    cnt[0]+=l; cnt[1]+=l2; cnt[2]+=1
for _ in range(6000):
    n=random.randint(3,5); pts=['a','b']+list(range(n)); lab=[random.choice("ABCD") for _ in range(n)]
    A,B,C,D=({i for i in range(n) if lab[i]==l} for l in "ABCD")
    c=rc(pts); impose(c,A,B,C|D); assert cind(c,A,B,C) and cind(c,A,B|C,D)
    c=rc(pts); impose(c,A,B,C); impose(c,A,B|C,D); assert cind(c,A,B,C|D)
    c=rc(pts); impose(c,A|D,B,C); assert cind(c,A,B,C) and cind(c,D,A|B,C)
    c=rc(pts); impose(c,A,B,C); impose(c,D,A|B,C); assert cind(c,A|D,B,C)
print("4 ok: tree part on %d random configurations (%d / %d with the independence true), choice part on 6000"%(cnt[2],cnt[0],cnt[1]))
# ---------- 5   claim in Lemma 4.1(iv).  Leaves m,h1,h2,k2 with t1=med(m,h1,h2), t2=med(m,h2,k2), t1 between m and t2.
def med(t,x,y,z): return next(u for u in path(t,x,y) if u in set(path(t,x,z))&set(path(t,y,z)))
def cone(t,v,x):
    """vertices of the component of t-v containing the leaf x"""
    w=path(t,v,x)[1]; seen={v,w}; st=[w]
    while st:
        for q in t[st.pop()]:
            if q not in seen: seen.add(q); st.append(q)
    return seen-{v}
done=0; worst=9
while done<40000:
    n=random.randint(4,9); t=rtree(list(range(n)))
    p,q=random.sample(range(n),4),random.sample(range(n),4)
    ok=True; T=[]
    for (m_,h1,h2,k2) in (p,q):
        t1,t2=med(t,m_,h1,h2),med(t,m_,h2,k2)
        ok&= t1!=t2 and t1 in path(t,m_,t2); T.append((t1,t2))
    if not ok or T[0][0]==T[1][0] or T[0][1]==T[1][1]: continue
    good=0
    for i,reps in ((0,(1,2)),(1,(2,3))):
        for r in reps:
            good+= T[1][i] not in cone(t,T[0][i],p[r]) and T[0][i] not in cone(t,T[1][i],q[r])
    assert good>=1; done+=1; worst=min(worst,good)
print("5 ok: claim in Lemma 4.1(iv) on %d configurations"%done)
