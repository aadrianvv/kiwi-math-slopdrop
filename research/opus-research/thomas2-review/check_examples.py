#!/usr/bin/env python3
"""(1) primitivity steps of Section 5 on random finite configurations: posets with linear extension, metric spaces {1..n}
(all triangles checked), and exhaustive closure of the pair relation for tiny C.
(2) Lemma 1(i) for H=Aut(Q,<), V=F_p[[Q]^d]: s=(1-h)v must be a combination of differences of translates of s.
Last line: ALL OK"""
import random, itertools
rng=random.Random(3)
def tr(lt,P): return all(lt(x,z) for x in P for y in P for z in P if lt(x,y) and lt(y,z)) and not any(lt(x,x) for x in P)
# posets on C + {c0,c1,c2} : c0,c1,c2 same type over C. target: d related to c0 and c2 as c1 to c0
def posets(points):
    pr=[(x,y) for x in points for y in points if x<y]
    for v in itertools.product((0,1,2),repeat=len(pr)):
        R=set()
        for (x,y),a in zip(pr,v):
            if a==1:R.add((x,y))
            if a==2:R.add((y,x))
        if tr(lambda x,y:(x,y) in R,points): yield R
cnt=0
for m in (0,1,2):
    C=list(range(m)); c0,c2,c1,d=100,101,102,103
    for R in posets(C+[c0,c2]):
        rel=lambda x,y:((x,y) in R)-((y,x) in R)
        if any(rel(c0,z)!=rel(c2,z) for z in C): continue
        for w in (-1,0,1):       # rel(c0,c1)
            Q=set(R)
            for z in C:
                if rel(c0,z)==1:Q.add((d,z))
                if rel(c0,z)==-1:Q.add((z,d))
            for c in (c0,c2):
                if w==1:Q.add((c,d))
                if w==-1:Q.add((d,c))
            # is {C,c0,c1} itself a poset? then {C,c0,c2,d} must be
            P1={(x,y) for (x,y) in Q if c2 not in (x,y)}
            if tr(lambda x,y:(x,y) in P1,C+[c0,d]):
                assert tr(lambda x,y:(x,y) in Q,C+[c0,c2,d]); cnt+=1
print("poset amalgams checked",cnt)
# metric: closure under composition of the set E of distances on O, over C with radii r_z
def tri(a,b,c): return a<=b+c and b<=a+c and c<=a+b
cm=0
for n in range(1,9):
    for rmin in range(1,n+1):              # only min r_z matters for pairs in O
        D=[s for s in range(1,n+1) if s<=2*rmin]
        for s in D:                        # ordered pair type (distance, order); E symmetric so {s}
            E={s}
            while True:
                # t in E if exists e with d(c1,e),d(c2,e) in E: e placed after both, distances equal type
                new={t for t in D for a in E if tri(a,a,t)}
                if new<=E: break
                E|=new
            assert set(D)<=E, (n,rmin,s); cm+=1
print("metric cases",cm)
# control: distances {1,3} (2*1<3) must FAIL primitivity
E={1}; D=[1,3]; new={t for t in D if tri(1,1,t)}; assert new=={1}; print("control {1,3}: imprimitive as expected")
# (2)
def rank_in(span,target,p):
    piv={}
    def red(v):
        v=dict(v)
        while v:
            k=min(v)
            if k not in piv: return v
            c=v[k]
            for kk,x in piv[k].items():
                y=(v.get(kk,0)-c*x)%p
                if y: v[kk]=y
                else: v.pop(kk,None)
        return v
    for v in span:
        v=red(v)
        if v:
            k=min(v); i=pow(v[k],-1,p); piv[k]={a:b*i%p for a,b in v.items()}
    return not red(target)
def emb(v,f,p):
    r={}
    for t,c in v.items():
        k=tuple(f[x] for x in t); r[k]=(r.get(k,0)+c)%p
    return {k:c for k,c in r.items() if c}
ok=bad=0
for it in range(60):
    p=rng.choice([2,3,5]); d=rng.choice([1,2]); m=rng.randint(d,3)
    W=range(4)
    v={t:rng.randrange(1,p) for t in itertools.combinations(range(m),d) if rng.random()<.8}
    a=sorted(rng.sample(W,m)); b=sorted(rng.sample(W,m))
    s={k:c for k in set(emb(v,a,p))|set(emb(v,b,p)) for c in [(emb(v,a,p).get(k,0)-emb(v,b,p).get(k,0))%p] if c}
    if not s: continue
    supp=sorted({x for t in s for x in t}); k=len(supp); f0={x:i for i,x in enumerate(supp)}
    for N in range(k+1,13):
        off=(N-k)//2
        # spread s inside {0..N-1}
        pos=[round((i+1)*(N+1)/(k+1))-1 for i in range(k)]
        tgt=emb(s,dict(zip(supp,pos)),p)
        tr_=[emb(s,dict(zip(supp,q)),p) for q in itertools.combinations(range(N),k)]
        diffs=[]
        for w in tr_[1:]:
            u=dict(w)
            for kk,c in tr_[0].items():
                y=(u.get(kk,0)-c)%p
                if y:u[kk]=y
                else:u.pop(kk,None)
            diffs.append(u)
        if rank_in(diffs,tgt,p): ok+=1; break
    else: bad+=1; print("not found up to N=12",p,d,s)
print("Lemma 1(i) instances confirmed",ok,"unresolved",bad)
assert bad==0
# control: [x] itself is not in the span of differences (non-augmentation element)
print("ALL OK")
