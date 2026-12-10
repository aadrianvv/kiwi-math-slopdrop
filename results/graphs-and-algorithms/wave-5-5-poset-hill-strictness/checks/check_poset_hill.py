from itertools import permutations, combinations

def pattern(w, lt, a):
    occ = []
    for i, j, k in combinations(range(len(w)), 3):
        x,y,z = (w[i],w[j],w[k]) if a else (w[i],w[k],w[j])
        if lt(x,y) and lt(z,y) and not lt(x,z) and not lt(z,x):
            occ.append((k,j))
    return sorted(occ)

def swap(w,k,j):
    w=list(w);w[k],w[j]=w[j],w[k];return tuple(w)

def forbidden(n,lt):
    inc=lambda a,b: not (lt(a,b) or lt(b,a))
    for a,b,c,y in permutations(range(n),4):
        if lt(a,b) and lt(b,y) and lt(c,y) and inc(c,a) and inc(c,b):
            return True
    for a,x,b,y,t in permutations(range(n),5):
        if (lt(a,y) and lt(x,y) and lt(x,t) and lt(b,t) and inc(a,x)
            and inc(x,b) and inc(a,b) and inc(a,t) and inc(b,y) and inc(y,t)):
            return True
    return False

total=0
for n in range(1,6):
    allpairs=list(combinations(range(n),2))
    for bits in range(1<<len(allpairs)):
        edges={p for i,p in enumerate(allpairs) if bits>>i&1}
        lt=lambda a,b:(a,b) in edges
        if any(lt(a,b) and lt(b,c) and not lt(a,c) for a,b,c in combinations(range(n),3)):
            continue
        free=not forbidden(n,lt)
        av_a=av_b=0
        for w in permutations(range(n)):
            A,B=pattern(w,lt,True),pattern(w,lt,False)
            av_a+=not A;av_b+=not B
            if free and A and (not B or A[-1][0]<=B[0][0]):
                v=swap(w,*A[-1])
                A1,B1=pattern(v,lt,True),pattern(v,lt,False)
                assert B1[0]==A[-1] and (not A1 or A1[-1][0]<=B1[0][0])
        assert av_a<=av_b
        assert (av_a==av_b)==free
        total+=1
print(f"Passed count and reverse-invariant checks for {total} naturally labeled posets through order 5.")

# Find each induced witness and verify the construction also in larger posets.
import random
rng=random.Random(5718)
tested=[0,0]
for _ in range(400):
    n=rng.randrange(6,11)
    E={(a,b) for a,b in combinations(range(n),2) if rng.random()<0.25}
    for b in range(n):
        E |= {(a,c) for a,c in combinations(range(n),2) if (a,b) in E and (b,c) in E}
    def lt(a,b): return (a,b) in E
    def inc(a,b): return not (lt(a,b) or lt(b,a))
    R1=next(((z,u,y,x) for z,u,y,x in permutations(range(n),4)
             if lt(z,u) and lt(u,y) and lt(x,y) and inc(x,z) and inc(x,u)),None)
    R2=next(((a,x,b,y,t) for a,x,b,y,t in permutations(range(n),5)
             if lt(a,y) and lt(x,y) and lt(x,t) and lt(b,t) and inc(a,x)
             and inc(x,b) and inc(a,b) and inc(a,t) and inc(b,y) and inc(y,t)),None)
    for i,pat in enumerate((R1,R2)):
        if not pat: continue
        if i==0:
            z,u,y,x=pat
            w=[p for p in reversed(range(n)) if p not in (u,x,z)]
            w.insert(w.index(y),u);w.extend((x,z))
        else:
            a,x,b,y,t=pat
            U={p for p in range(n) if lt(a,p)}
            V={p for p in U if p != y and not lt(p,y)}
            w=sorted(V,reverse=True)+[a,y]+sorted(U-V-{y},reverse=True)
            w+=sorted(set(range(n))-U-{a,x,b},reverse=True)+[x,b]
        w=tuple(w)
        A,B=pattern(w,lt,True),pattern(w,lt,False)
        assert A[-1][0]==n-2 and (not B or B[0][0]>=n-2)
        q=swap(w,*A[-1])
        assert pattern(q,lt,False)[0]==A[-1] and pattern(q,lt,True)[-1][0]==n-1
        while cur:=pattern(w,lt,False):
            w=swap(w,*cur[0])
        while A:=pattern(w,lt,True):
            B=pattern(w,lt,False)
            if B and B[0][0]<A[-1][0]:break
            w=swap(w,*A[-1])
        else: raise AssertionError("certificate erroneously mapped into the image")
        tested[i]+=1
print(f"Verified reverse-failure witnesses on larger generated posets: R1 {tested[0]}, R2 {tested[1]}.")
