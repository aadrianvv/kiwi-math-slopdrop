#!/usr/bin/env python3
"""Lower bounds for the number of closed supergroups on sets of pairs, by joins of orbit partitions of explicit groups.
Usage: pair_reducts.py case arity [samples]      case J2: M = {(a,b): a<b in Q}, G = Aut(Q;<)
                                                 case grid: M = Q x Q, G = Aut(Q;<) x Aut(Q;<)
Pool: (1) for "same first coordinate" (R): the group of all permutations fixing every row and increasing on it, given by its invariants,
extended by one map: base map (identity, reversal, cut-and-swap, transposition), row map (identity, cut-and-swap, transposition in
one row), pattern of reversed rows (none, all, half of the rows, one row); the same for the second coordinate (C);
(2) maps induced by the coordinates, over ALL configurations of the tuple relative to the break points;
(3) Aut, Aut+-, circular, circular+- of the four lexicographic orders up to reversal, given by their invariants; Sym.
Output: number of different orbit systems at the arity after closing under joins, by preserved equivalence relations."""
import sys, itertools, random
from fractions import Fraction as Fr
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
case,n=sys.argv[1],int(sys.argv[2]); S=int(sys.argv[3]) if len(sys.argv)>3 else 8000; J=case=="J2"; rnd=random.Random(5); one=Fr(1)
def rk(v): s=sorted(set(v)); return [s.index(x) for x in v]
def typ(t):
    if J: r=rk([x for p in t for x in p]); return tuple(zip(r[::2],r[1::2]))
    return tuple(zip(rk([a for a,b in t]),rk([b for a,b in t])))
base={"id":lambda a:a,"rev":lambda a:-a,"cut":lambda a:-1/a,"tr":lambda a:{1:Fr(2),2:one}.get(a,a)}
c0=Fr(23,22)                             # cut of the half line; never a sampled value
Hrev,Hcut=(lambda y:1/y),(lambda y:1/(1-y/c0) if y<c0 else 1-c0/y)
fcore={"id":lambda a,y:y,"cut":lambda a,y:Hcut(y) if J else -1/y,"tr":lambda a,y:{1:Fr(2),2:one}.get(y,y) if a==1 else y}
eps={"none":lambda a:0,"all":lambda a:1,"half":lambda a:a<0,"one":lambda a:a==1}
def rowmap(f,c,e):
    lam={}
    def s(p):
        a,b=p; a2=base[f](a)
        if a2 not in lam: lam[a2]=Fr(rnd.randint(1,10**6),rnd.randint(1,10**6))
        y=fcore[c](a,b-a if J else b)
        if eps[e](a): y=Hrev(y) if J else -y
        return (a2,a2+y*lam[a2]) if J else (a2,y+lam[a2])
    return s
mir=(lambda p:(-p[1],-p[0])) if J else (lambda p:(p[1],p[0]))
# all types of n-tuples of distinct elements
types=set()
if J:
    def weak(m): return {tuple(rk(v)) for v in itertools.product(range(m),repeat=m)}
    for r in weak(2*n):
        t=tuple(zip(r[::2],r[1::2]))
        if all(a<b for a,b in t) and len(set(t))==n: types.add(t)
else:
    w={tuple(rk(v)) for v in itertools.product(range(n),repeat=n)}
    for x in w:
        for y in w:
            t=tuple(zip(x,y))
            if len(set(t))==n: types.add(t)
types=sorted(types); ix={t:i for i,t in enumerate(types)}; N=len(types)
perms=list(itertools.permutations(range(n)))
PI=np.array([[ix[tuple(t[i] for i in p)] for p in perms] for t in types],dtype=np.int32)
def comp(I,K):
    c,l=connected_components(coo_matrix((np.ones(len(I),dtype=np.int8),(I,K)),shape=(N,N)),directed=False)
    _,first,inv=np.unique(l,return_index=True,return_inverse=True); return first[inv].astype(np.int32)
idt=np.arange(N,dtype=np.int32)
def part(edges,start=idt):
    e=np.array(sorted(edges),dtype=np.int32).reshape(-1,2)
    return comp(np.concatenate([idt,PI[e[:,0]].ravel()]),np.concatenate([start,PI[e[:,1]].ravel()]))
def byinv(F): d={}; return np.array([d.setdefault(F(t),i) for i,t in enumerate(types)],dtype=np.int32)
P={}
def put(x,name): P.setdefault(x.tobytes(),name)
# (1)
def rowinv(t):
    r=rk([a for a,b in t]); return tuple((x,sum(1 for j in range(n) if r[j]==x and t[j][1]<t[i][1])) for i,x in enumerate(r))
mirt=lambda t:typ([mir(p) for p in t]) if not J else typ([(-b,-a) for a,b in t])
W0=byinv(rowinv); W1=byinv(lambda t:rowinv(mirt(t)))
V=[Fr(x) for x in (-9,-5,-3,-1)]+[Fr(k,5) for k in (1,2,3,4)]+[one]*4+[Fr(k,5) for k in (6,7,8,9)]+[Fr(2)]*4+[Fr(x) for x in (3,5,9,14)]
Vp=[v for v in V if v>0]; sam=[]
while len(sam)<S:
    A=[rnd.choice(V) for _ in range(rnd.randint(1,n))]; s=set()
    for _ in range(8*n):
        a=rnd.choice(A); s.add((a,a+rnd.choice(Vp)) if J else (a,rnd.choice(V)))
        if len(s)==n: break
    if len(s)==n: s=list(s); rnd.shuffle(s); sam.append(s)
for f in base:
    for c in fcore:
        for e in eps:
            E0=set(); E1=set()
            for s in sam:
                g=rowmap(f,c,e); t=[g(p) for p in s]
                E0.add((ix[typ(s)],ix[typ(t)])); E1.add((ix[typ([mir(p) for p in s])],ix[typ([mir(p) for p in t])]))
            put(part(E0,W0),("R",f,c,e)); put(part(E1,W1),("C",f,c,e))
# (2)
def places(k,special):                   # increasing maps of 0..k-1 to values, all positions relative to the special values
    sp=sorted(special); out=[]
    def rec(i,pos,cur):                  # pos: 2j = gap j, 2j+1 = special j
        if i==k:
            vals=[]; 
            for m,q in enumerate(cur):
                if q%2: vals.append(sp[q//2])
                else:
                    lo=sp[q//2-1] if q else sp[0]-1; hi=sp[q//2] if q//2<len(sp) else sp[-1]+1
                    vals.append(lo+(hi-lo)*Fr(m+1,k+1))
            out.append(vals); return
        for q in range(pos,2*len(sp)+1): rec(i+1,q+(q%2),cur+[q])
    rec(0,0,[]); return out
half={"id":[Fr(0)],"rev":[Fr(0)],"cut":[Fr(0)],"tr":[one,Fr(2)]}
reps=[t for i,t in enumerate(types) if i==PI[i].min()]
def induced(f,g,swap):
    E=set()
    for t in reps:
        if J:
            for v in places(max(b for a,b in t)+1,half[f]):
                if f in("cut","rev") and 0 in v: continue
                E.add((ix[t],ix[typ([tuple(sorted((base[f](v[a]),base[f](v[b])))) for a,b in t])]))
        else:
            for v in places(max(a for a,b in t)+1,half[f]):
                if f=="cut" and 0 in v: continue
                for u in places(max(b for a,b in t)+1,half[g]):
                    if g=="cut" and 0 in u: continue
                    s=[(base[f](v[a]),base[g](u[b])) for a,b in t]; E.add((ix[t],ix[typ([p[::-1] for p in s] if swap else s)]))
    return part(E)
if J:
    for f in base: put(induced(f,None,0),("induced",f))
else:
    for f in ("id","rev","cut"):
        for g in ("id","rev","cut"):
            for sw in (0,1): put(induced(f,g,sw),("product",f,g,sw))
    put(induced("tr","id",0),"tr x id"); put(induced("id","tr",0),"id x tr")
# (3)
def lexkey(t,order,sb): return tuple(rk([(p[0],sb*p[1]) if order==0 else (p[1],sb*p[0]) for p in t]))
rot=lambda k:min(tuple((x+i)%n for x in k) for i in range(n)); rev=lambda k:tuple(n-1-x for x in k)
for order in (0,1):
    for sb in (1,-1):
        for nm,F in (("A",lambda k:k),("B",lambda k:min(k,rev(k))),("C",rot),("D",lambda k:min(rot(k),rot(rev(k))))):
            put(byinv(lambda t:F(lexkey(t,order,sb))),("lex",order,sb,nm))
put(np.zeros(N,dtype=np.int32),"Sym")
cyc=[np.frombuffer(b,dtype=np.int32) for b in P]; al={idt.tobytes()}; fr=[idt]
while fr:
    x=fr.pop()
    for y in cyc:
        z=comp(np.concatenate([idt,idt]),np.concatenate([x,y])); b=z.tobytes()
        if b not in al: al.add(b); fr.append(z)
    if len(al)>1500: print("more than 1500"); break
pq=list(itertools.combinations(range(n),2))
R_=[frozenset(q for q in pq if t[q[0]][0]==t[q[1]][0]) for t in types]; C_=[frozenset(q for q in pq if t[q[0]][1]==t[q[1]][1]) for t in types]
def cls(x):
    r=all(R_[i]==R_[j] for i,j in enumerate(x)); c=all(C_[i]==C_[j] for i,j in enumerate(x))
    if r or c: return "R and C" if r and c else ("R only" if r else "C only")
    return "{R,C}" if all({R_[i],C_[i]}=={R_[j],C_[j]} for i,j in enumerate(x)) else "neither"
print(f"{case}: arity {n}, {N} types, {len(P)} systems in the pool, {len(al)} systems after joins",dict(sorted(Counter(cls(np.frombuffer(b,dtype=np.int32)) for b in al).items())))
