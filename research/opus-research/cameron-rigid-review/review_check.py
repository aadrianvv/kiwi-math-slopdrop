"""AI-generated referee script (standard library only); independent of the author's check.py.
Trees on a leaf set are given by their nontrivial splits (bitmasks), no graph is built.   python3 -I review_check.py"""
import itertools as it, collections, sys
def binary_trees(n):
    """all binary trees with leaves 0..n-1, as frozensets of splits; a split = the side NOT containing leaf 0 (incl. trivial)"""
    T=[frozenset([0b10])]                       # n=2, one edge
    for z in range(2,n):
        U=[]
        for t in T:
            for e in t:                          # subdivide edge e, hang z there
                new={(s|1<<z) if (s&e)==e and s!=e else s for s in t}
                new|={e,e|1<<z,1<<z}
                U.append(frozenset(new))
        T=U
    assert len(set(T))==len(T); return T
def canon(s,full): return full^s if s&1 else s
def act(t,p,full):
    return frozenset(canon(sum(1<<p[i] for i in range(len(p)) if s>>i&1),full) for s in t)
def order(p):
    q=list(p);k=1
    while q!=list(range(len(p))): q=[p[i] for i in q];k+=1
    return k
# (e) rigidity: orders 2,3 die by the cycle argument; orders 5,7 must preserve no binary tree
for n in (5,6,7):
    T=binary_trees(n); full=(1<<n)-1; P=[p for p in it.permutations(range(n)) if order(p) in (5,7)]
    assert not any(act(t,p,full)==t for p in P for t in T)
    print("rigidity n=%d: %d trees, %d permutations of order 5 or 7, none preserves a tree"%(n,len(T),len(P)))
# (h) five-point example, all choice functions commuting with the 5-cycle
S2=[frozenset(s) for k in (2,3) for s in it.combinations(range(5),k)]
rot=lambda s:frozenset((x+1)%5 for x in s)
orbs=[];seen=set()
for s in S2:
    if s not in seen:
        o=[s]
        while rot(o[-1])!=s:o.append(rot(o[-1]))
        orbs.append(o);seen|=set(o)
assert [len(o) for o in orbs]==[5]*4
num=0
for ch in it.product(*[sorted(o[0]) for o in orbs]):
    c={}
    for o,x in zip(orbs,ch):
        for i,s in enumerate(o): c[s]=(x+i)%5
    assert all(c[s] in s for s in S2)
    au=[p for p in it.permutations(range(5)) if all(c[frozenset(p[i] for i in s)]==p[c[s]] for s in S2)]
    assert (1,2,3,4,0) in au and len(au)==5
    full=31; assert all([p for p in au if act(t,p,full)==t]==[(0,1,2,3,4)] for t in binary_trees(5)); num+=1
print("5-point example: %d equivariant (T,R) on Z_5, each with automorphism group C5; with each of the 15 D-structures: trivial"%num)
# (i) Question 2.3
for k in range(1,8):
    R={(x,y,z) for x in range(k) for y in range(k) for z in range(k) if len({x,y,z})==3 and x<z and y<z}
    a=[p for p in it.permutations(range(k)) if all((p[x],p[y],p[z]) in R for x,y,z in R)]
    print("Q2.3 k=%d: |Aut(S)|=%d"%(k,len(a)),end="; ")
print()
# (c) independence relation, tree part.  leaves 0=a', 1=a.  displayed split L|U with a' in U.
def disp(t,L,U): return any(s&L==L and not s&U for s in t)
def below_or_offedge(t,B,x,y):
    """condition 2: if x,y are attached to the same edge of tree(B) then x strictly nearer to the bottom (away from a')"""
    X,Y=1<<x,1<<y; r=B
    L=(r-1)&r
    while L:
        U=B^L
        if not L&1 and disp(t,L,U) and disp(t,L|X,U) and disp(t,L,U|X) and disp(t,L|Y,U) and disp(t,L,U|Y):
            return disp(t,L|X,U|Y)
        L=(L-1)&r
    return True
def bits(m): return [i for i in range(12) if m>>i&1]
def ind(t,A,B,C):
    B|=3
    return not (A&C&~B) and all(below_or_offedge(t,B,x,y) for x in bits(A&~B) for y in bits(C&~B))
cnt=0;true=0
for n in (4,5,6):
    for t in binary_trees(n):
        for lab in it.product(range(4),repeat=n-2):
            A,B,C,D=(sum(1<<(i+2) for i,l in enumerate(lab) if l==j) for j in range(4))
            i1=ind(t,A,B,C); 
            assert ind(t,A,B,C|D)==(i1 and ind(t,A,B|C,D))
            assert ind(t,A|D,B,C)==(i1 and ind(t,D,A|B,C))
            cnt+=1; true+=i1
print("transitivity+monotonicity, both sides, exhaustive on <=6 leaves: %d labelled trees (%d independent)"%(cnt,true))
def restr(t,M):
    r=set()
    for s in t:
        s&=M
        if s and s!=M: r.add(s)
    return frozenset(r)
for nb,na,nc in ((0,1,1),(0,2,1),(0,1,2),(1,1,1),(0,2,2),(1,2,1),(1,1,2),(1,2,2)):
    n=2+nb+na+nc; B=(1<<2+nb)-1; A=((1<<na)-1)<<(2+nb); C=((1<<nc)-1)<<(2+nb+na)
    f=collections.Counter()
    TA=set();TC=set()
    for t in binary_trees(n):
        ra,rc=restr(t,A|B),restr(t,B|C); TA.add(ra);TC.add(rc)
        if ind(t,A,B,C): f[ra,rc]+=1
    comp=[(x,y) for x in TA for y in TC if restr(x,B)==restr(y,B)]
    assert set(f)==set(comp) and all(f[k]==1 for k in comp)
    print("existence+stationarity |B|=2+%d |A|=%d |C|=%d: %d pairs of types, exactly one independent amalgam each"%(nb,na,nc,len(comp)))
