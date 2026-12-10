#!/usr/bin/env python3
"""Find rank-seven binary single-triangle witnesses for the two marked patterns."""
import itertools as it
import random

def xor(seq):
    a=0
    for v in seq: a^=v
    return a

def add(A,x):
    return A|frozenset(x^y for y in A) if x not in A else A

def span(seq):
    A=frozenset({0})
    for x in seq:A=add(A,x)
    return A

def qr(a):return a>>1  # quotient by the marked point p=1

def rank_con(a):
    mask=(1<<len(a))-1
    V={frozenset({0}):0}; U=[frozenset({0})]
    G=[dict()]
    v=[0]*(mask+1)
    for s in range(1,mask+1):
        bit=s&-s; x=a[bit.bit_length()-1]; i=v[s-bit]
        j=G[i].get(x)
        if j is None:
            W=add(U[i],x)
            j=V.get(W)
            if j is None:
                j=len(U);V[W]=j;U.append(W);G.append({})
            G[i][x]=j
        v[s]=j
    k=[len(u).bit_length()-1 for u in U]
    r=k[v[mask]]
    return r==7 and all(k[v[s]]+k[v[mask^s]]-r>=(2 if (s.bit_count()>1 and (mask^s).bit_count()>1) else 1) for s in range(1,mask,2))

def patterns(P,T):
    cols=set(qr(x) for x in P if x!=1)
    dirs=set(cols)-{qr(T[1])}
    lines=sorted({frozenset({a,b,a^b}) for a,b in it.combinations(dirs,2) if a^b in dirs},key=lambda p:tuple(sorted(p)))
    rg3={span(t) for t in it.combinations(dirs,3)}
    rg3={X:X for X in rg3 if len(X)==8}
    cubes=[]; k4=[]
    for X in rg3:
        n=len(X&dirs)
        if n==7:cubes.append(X)
        if n>=6:k4.append(X)
    fours=[(b,span(b)) for b in it.combinations(cols,4) if xor(b)==0]
    # A C4 in Q may have a triangle lift only if the p-coordinate changes.
    # Require at least one choice of lifts with sum zero, as appropriate for P|B.
    def liftable4(B):
        return any(xor(X)==0 for X in it.product(*(tuple(x for x in P if qr(x)==q) for q in B)))
    cube_debts=[(A,B) for A in cubes for B,V in fours if A&V=={0} and liftable4(B)]
    m=qr(T[1])
    hub_debts=[(C,B) for C in k4 for B in lines if C&span(B)=={0} and m not in span(it.chain(C,B))]
    return cube_debts,hub_debts

def build(base, rng, n):
    s=set(base)
    if sum(xor(t)==0 for t in it.combinations(s,3))!=1:return None
    while len(s)<n:
        xx={a^b for a,b in it.combinations(s,2)}
        pool=sorted(set(range(1,128))-s-xx)
        if not pool:return None
        s.add(rng.choice(pool))
    return sorted(s)

def run():
    rng=random.Random(878124)
    init=[
        ('cube',[1,3,5,7,9,11,13,15,16,32,64,112,50,51],(1,50,51)),
        ('hub',[1,2,3,5,9,13,17,33,65,49,81,97],(1,2,3))]
    for tag,base,T in init:
        found=0
        for _ in range(120):
            P=build(base,rng,18)
            if not P:continue
            cd,hd=patterns(P,T)
            if tag=='cube' and (not cd or len(set(A for A,B in cd))!=1 or hd):continue
            if tag=='hub' and (cd or not hd):continue
            if not rank_con(P):continue
            print(tag,P,'cubes',len(cd),'hubs',len(hd),flush=True)
            found+=1
            if found==2:break
        assert found,tag

if __name__=='__main__':run()
