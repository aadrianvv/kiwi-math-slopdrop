#!/usr/bin/env python3
"""Lower bounds for the number of closed supergroups on sets of pairs, by joins of orbit partitions of explicit groups.
Usage: pair_reducts.py case arity samples        case J2: M = {(a,b): a<b in Q}, G = Aut(Q;<)
                                                 case grid: M = Q x Q, G = Aut(Q;<) x Aut(Q;<)
Pool: (1) maps of the base coordinate (identity, reversal, cut-and-swap, transposition) combined with independent increasing maps
of the fibres, twisted by a fibre map (identity, cut-and-swap, transposition in one fibre) and by a pattern of reversals of fibres
(none, all, half of the fibres, one fibre); the same for the other coordinate; (2) maps induced by the coordinates;
(3) the groups Aut, Aut+-, circular, circular+- of the four lexicographic orders up to reversal, given by their invariants; Sym.
Output: number of different orbit systems at the arity, after closing under joins."""
import sys, itertools, random
from fractions import Fraction as Fr
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
case,n,S=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); J=case=="J2"; rnd=random.Random(5)
def typ(t):
    if J:
        r={v:i for i,v in enumerate(sorted({x for p in t for x in p}))}; return tuple((r[a],r[b]) for a,b in t)
    r={v:i for i,v in enumerate(sorted({a for a,b in t}))}; q={v:i for i,v in enumerate(sorted({b for a,b in t}))}
    return tuple((r[a],q[b]) for a,b in t)
one=Fr(1)
base={"id":lambda a:a,"rev":lambda a:-a,"cut":lambda a:-1/a if a else a,"tr":lambda a:{1:Fr(2),2:one}.get(a,a)}
# maps of the line and of the half line (0,oo)
Lrev,Hrev=(lambda y:-y),(lambda y:1/y)
Lcut=lambda y:-1/y if y else y
Hcut=lambda y:1/(1-y) if y<1 else (1-1/y if y>1 else y)
fcore={"id":lambda a,y:y,"cut":lambda a,y:(Hcut if J else Lcut)(y),"tr":lambda a,y:{1:Fr(2),2:one}.get(y,y) if a==1 else y}
eps={"none":lambda a:0,"all":lambda a:1,"half":lambda a:a<0,"one":lambda a:a==1}
def fibre(f,c,e):
    def mk():
        lam={}
        def s(p):
            a,b=p; a2=base[f](a)
            if a2 not in lam: lam[a2]=Fr(rnd.randint(1,10**6),rnd.randint(1,10**6))+(0 if J else rnd.randint(-5,5))
            y=b-a if J else b
            y=fcore[c](a,y)
            if eps[e](a): y=(Hrev if J else Lrev)(y)
            return (a2,a2+y*lam[a2]) if J else (a2,y+lam[a2])
        return s
    return mk
mir=(lambda p:(-p[1],-p[0])) if J else (lambda p:(p[1],p[0]))
gens=[]
for f in base:
    for c in fcore:
        for e in eps:
            m=fibre(f,c,e); gens.append(((f,c,e,"base 1"),m))
            def m2(m=m):
                s=m(); return lambda p:mir(s(mir(p)))
            gens.append(((f,c,e,"base 2"),m2))
if J:
    for f in base: gens.append((("induced",f),lambda f=f:(lambda p:tuple(sorted(map(base[f],p))))))
else:
    for f in base:
        for g in base:
            gens.append((("product",f,g),lambda f=f,g=g:(lambda p:(base[f](p[0]),base[g](p[1])))))
            gens.append((("swap",f,g),lambda f=f,g=g:(lambda p:(base[g](p[1]),base[f](p[0])))))
# sampling: a few base values and a few fibre values from a grid with 4 points in every gap of the special values 0,1,2
V=[Fr(x) for x in (-9,-5,-3,-1)]+[Fr(k,5) for k in (1,2,3,4)]+[one]*4+[Fr(k,5) for k in (6,7,8,9)]+[Fr(2)]*4+[Fr(x) for x in (3,5,9,14)]
Vp=[v for v in V if v>0]; sam=[]
while len(sam)<S:
    A=[rnd.choice(V) for _ in range(rnd.randint(1,n))]; B=[rnd.choice(Vp if J else V) for _ in range(rnd.randint(1,n))]
    s=set()
    for _ in range(4*n):
        a=rnd.choice(A)
        if not J: s.add((a,rnd.choice(B)))
        else:
            b=a+rnd.choice(B) if rnd.random()<.5 else rnd.choice(A+B); s.add((a,b)) if a<b else None
        if len(s)==n: break
    if len(s)==n:
        s=list(s); rnd.shuffle(s)
        if rnd.random()<.5: s=[mir(p) for p in s]
        sam.append(s)
perms=list(itertools.permutations(range(n))); ap=lambda t:[tuple(t[i] for i in p) for p in perms]
# renormalised permuted types: ranks do not depend on the order of the tuple, so permuting is enough
types=set(); st=[typ(s) for s in sam]
for t in set(st): types.update(ap(t))
imgs=[]
for name,mk in gens:
    pr=set()
    for u,s in zip(st,sam):
        g=mk(); v=typ([g(p) for p in s])
        if v!=u: pr.add((u,v))
    imgs.append((name,pr))
    for u,v in pr:
        if v not in types: types.update(ap(v))
types=sorted(types); ix={t:i for i,t in enumerate(types)}; N=len(types)
def comp(I,K):
    c,l=connected_components(coo_matrix((np.ones(len(I),dtype=np.int8),(I,K)),shape=(N,N)),directed=False)
    _,first,inv=np.unique(l,return_index=True,return_inverse=True); return first[inv].astype(np.int32)
P={}
for name,pr in imgs:
    e=[(ix[a],ix[b]) for u,v in pr for a,b in zip(ap(u),ap(v))]
    I=np.array([x for x,_ in e],dtype=int); K=np.array([y for _,y in e],dtype=int); P.setdefault(comp(I,K).tobytes(),name)
cnt1=len(P)
def lexkey(t,order,sb):
    k=[(p[0],sb*p[1]) if order==0 else (p[1],sb*p[0]) for p in t]; r={v:i for i,v in enumerate(sorted(k))}; return tuple(r[x] for x in k)
rot=lambda k:min(tuple((x+i)%n for x in k) for i in range(n)); rev=lambda k:tuple(n-1-x for x in k)
for order in (0,1):
    for sb in (1,-1):
        for nm,F in (("A",lambda k:k),("B",lambda k:min(k,rev(k))),("C",rot),("D",lambda k:min(rot(k),rot(rev(k))))):
            d={}; lab=np.array([d.setdefault(F(lexkey(t,order,sb)),i) for i,t in enumerate(types)],dtype=np.int32); P.setdefault(lab.tobytes(),("lex",order,sb,nm))
P.setdefault(np.zeros(N,dtype=np.int32).tobytes(),"Sym")
cyc=[np.frombuffer(b,dtype=np.int32) for b in P]; idt=np.arange(N,dtype=np.int32)
al={idt.tobytes()}; fr=[idt]
while fr:
    x=fr.pop()
    for y in cyc:
        z=comp(np.concatenate([idt,idt]),np.concatenate([x,y])); b=z.tobytes()
        if b not in al: al.add(b); fr.append(z)
    if len(al)>4000: print("more than 4000"); break
print(f"{case}: arity {n}, {N} types seen, {len(gens)} maps, {len(P)} systems in the pool, {len(al)} systems after joins")
# classification by the preserved equivalence relations: same first coordinate (R), same second coordinate (C)
from collections import Counter
pq=list(itertools.combinations(range(n),2))
R_=[frozenset(q for q in pq if t[q[0]][0]==t[q[1]][0]) for t in types]; C_=[frozenset(q for q in pq if t[q[0]][1]==t[q[1]][1]) for t in types]
def cls(x):
    r=all(R_[i]==R_[j] for i,j in enumerate(x)); c=all(C_[i]==C_[j] for i,j in enumerate(x))
    if r or c: return "R and C" if r and c else ("R only" if r else "C only")
    return "{R,C}" if all({R_[i],C_[i]}=={R_[j],C_[j]} for i,j in enumerate(x)) else "neither"
print("   ",dict(Counter(cls(np.frombuffer(b,dtype=np.int32)) for b in al)))
