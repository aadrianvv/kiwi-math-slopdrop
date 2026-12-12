"""Verification campaign (2026-12): counterexamples to the cone formula of PROOF.md section 1.

Part 1 checks explicit packing total colorings (colour i only on elements at total distance
>= i+1) of the cones over P4 (fan F4), C5 (wheel W5) and K1+C3 using fewer colours than the
formula. Part 2 computes the exact packing total chromatic number of fans F_n and wheels W_n,
n <= 8, using that T(cone) has diameter <= 3: colours >= 3 are singletons, so the value is
N + 2 - max(#C1 + #C2) over disjoint C1 independent in T and nonempty C2 with pairwise
T-distance >= 3. Colour-2 classes may contain one rim vertex; the bundled check
check_06_packing_total_cones.py allows only rim edges there, which is why it did not see this.
Pure Python 3, no dependencies; about 10 s.
"""
from itertools import combinations
from functools import lru_cache

def cone(parts):
    """parts: list of (s, is_cycle); returns vertex count (hub = last) and edge list."""
    E=[]; idx=0
    for s,cyc in parts:
        E+=[(j,j+1) for j in range(idx,idx+s-1)]
        if cyc: E.append((idx,idx+s-1))
        idx+=s
    E+=[(v,idx) for v in range(idx)]
    return idx+1,E

def total(n,E):
    els=[('v',v) for v in range(n)]+[('e',frozenset(e)) for e in E]
    adj={x:set() for x in els}
    for x,y in combinations(els,2):
        if x[0]=='v' and y[0]=='v': a=frozenset((x[1],y[1])) in {frozenset(e) for e in E}
        elif x[0]=='e' and y[0]=='e': a=bool(x[1]&y[1])
        else:
            v,e=(x[1],y[1]) if x[0]=='v' else (y[1],x[1]); a=v in e
        if a: adj[x].add(y); adj[y].add(x)
    dist={}
    for s in els:
        d={s:0}; fr=[s]
        while fr:
            nf=[]
            for u in fr:
                for w in adj[u]:
                    if w not in d: d[w]=d[u]+1; nf.append(w)
            fr=nf
        dist[s]=d
    return els,adj,dist

def formula(parts):
    n=sum(s for s,_ in parts); e=sum(s if c else s-1 for s,c in parts); a=b=I=0
    for s,c in parts:
        if c: a+=2*s//3; b+=s//3; I|=bool(s%3)
        else: a+=(2*s+1)//3; b+=(s+1)//3; I|=s%3!=1
    return n+2 if e==0 else 2*n+e+3-a-b-I

def check_coloring(parts,C1,C2):
    n,E=cone(parts); els,adj,dist=total(n,E)
    C1=[('v',x) if isinstance(x,int) else ('e',frozenset(x)) for x in C1]
    C2=[('v',x) if isinstance(x,int) else ('e',frozenset(x)) for x in C2]
    assert not set(C1)&set(C2) and set(C1)<=set(els) and set(C2)<=set(els)
    assert all(dist[x][y]>=2 for x,y in combinations(C1,2))
    assert all(dist[x][y]>=3 for x,y in combinations(C2,2))
    k=len(els)-len(C1)-len(C2)+2   # every other element gets its own colour >= 3
    return k

# hub is vertex n-1 in each cone
cases=[([(4,False)],[(0,1),(3,4),2],[(2,3),0]),          # F4: hub 4
       ([(5,True)],[(0,1),(3,5),2,4],[(2,3),0]),          # W5: hub 5
       ([(1,False),(3,True)],[(0,4),(2,3),1],[(1,2),0])]  # K1 + C3, hub 4
for parts,C1,C2 in cases:
    k=check_coloring(parts,C1,C2)
    print(f'cone over {parts}: valid packing total colouring with {k} colours; formula claims {formula(parts)}')
    assert k<formula(parts)

def exact(parts):
    n,E=cone(parts); els,adj,dist=total(n,E); N=len(els); ix={x:i for i,x in enumerate(els)}
    assert max(max(d.values()) for d in dist.values())<=3
    A=[sum(1<<ix[y] for y in adj[x]) for x in els]
    near=[sum(1<<ix[y] for y in els if dist[x][y]<=2) for x in els]
    @lru_cache(None)
    def ind(s):
        if not s: return 0
        j=(s&-s).bit_length()-1
        return max(ind(s&~(1<<j)),1+ind(s&~(1<<j)&~A[j]))
    best=0
    def rec(cand,c,size):
        nonlocal best
        if size: best=max(best,size+ind(((1<<N)-1)&~c))
        while cand:
            z=cand&-cand; cand^=z; j=z.bit_length()-1
            rec(cand&~near[j],c|z,size+1)
    rec((1<<N)-1,0,0)
    return N+2-best
for name,cyc,rng in (('W',True,range(3,9)),('F',False,range(2,9))):
    print(name,'exact:',{n:exact([(n,cyc)]) for n in rng},' formula:',{n:formula([(n,cyc)]) for n in rng})
