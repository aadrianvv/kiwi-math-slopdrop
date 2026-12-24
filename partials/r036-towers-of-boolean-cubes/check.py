"""Small independent check of both formulas via enumeration of shifted families.
Johnson–Leader–Russell Lemma 7 ensures some maximizing family is shifted.
No family with a missing rank can win at a budget s>=n. No proof uses this script.
"""
from itertools import combinations
from functools import lru_cache

@lru_cache(None)
def layer(n,i,b):
    candidates=list(combinations(range(n),i))
    preds={x: [x[:j]+(v-1,)+x[j+1:] for j,v in enumerate(x)
                if v and (j==0 or x[j-1]<v-1)] for x in candidates}
    def gen(k,U):
        if len(U)==b or k==len(candidates):
            yield tuple(U);return
        x=candidates[k]
        if all(y in U for y in preds[x]):yield from gen(k+1,U+[x])
        yield from gen(k+1,U)
    return list(gen(0,[]))

def solve(n):
    S=7*n//3
    states={(0,((),)): {(1,)}}
    for i in range(1,n+1):
        next_states={}
        for (used,A),vs in states.items():
            cap=S-used-(n-i)
            for B in layer(n,i,cap):
                if not B:continue
                P=[[j for j,x in enumerate(A) if set(x)<=set(y)] for y in B]
                # Padding gives exact sizes. Unless used, a set can simply be dropped.
                if any(not l for l in P):continue
                G=next_states.setdefault((used+len(B),B),set())
                for v in vs:
                    w=tuple(sum(v[j] for j in p) for p in P)
                    if any(all(a<=b for a,b in zip(w,x)) for x in G):continue
                    G.difference_update([x for x in G if all(a<=b for a,b in zip(x,w))])
                    G.add(w)
        states=next_states
    maximum=0
    for s in range(n,min(S,2**n-1)+1):
        maximum=max(maximum,max((x[0] for (t,_),vs in states.items() if s==t for x in vs),default=0))
        assert maximum**10*2**(max(0,2*s-3*n)) * (9**max(0,3*n-2*s)) <=2**(5*n+max(0,3*n-2*s))*9**max(0,2*s-3*n)
        if 2*s<3*n:assert maximum==2**(s-n)
        else:
            b,r=divmod(2*s-3*n,5)
            a=(n-3*b-r-2)//2
            if a>=0 or r in (0,3):assert maximum*2**max(0,-a)==2**max(a,0)*6**b*[2,3,5,8,13][r]
        D=7*n-3*s
        if D in (1,2,4):
            dim,h={1:(4,8),2:(5,14),4:(1,1)}[D]
            assert maximum==h*6**((n-dim)//3)
    print("verified",n)
if __name__=='__main__':
    for n in range(1,10):solve(n)

def check_orders(limit=7):
    """Enumerate naturally labelled orders with the needed ideal budgets."""
    best=[[0]*(7*n//3+1) for n in range(limit+1)]
    def step(n,paths):
        s=len(paths)-1
        if s<=7*n//3:
            best[n][s]=max(best[n][s],paths[(1<<n)-1])
        if n==limit or s+limit-n>7*limit//3:return
        # The strict predecessors of the new maximal element form an ideal D.
        for D in paths:
            ext=paths.copy()
            for I in sorted(paths):
                if I&D!=D:continue
                J=I|(1<<n)
                ext[J]=sum(ext.get(J^(1<<k),0) for k in range(n+1) if J>>k&1)
            step(n+1,ext)
    step(0,{0:1})
    for n in range(1,limit+1):
        m=0
        for s in range(n,len(best[n])):
            m=max(m,best[n][s])
            D=7*n-3*s
            if s+1>2**n:
                from math import factorial
                expect=factorial(n)
            elif 2*s<=3*n:expect=2**(s-n)
            elif D in (1,2,3,4):
                dim,h={1:(4,8),2:(5,14),3:(6,22),4:(1,1)}[D]
                expect=3 if D==3 and n==3 else h*6**((n-dim)//3)
            else:
                b,r=divmod(2*s-3*n,5)
                a=(n-3*b-r-2)//2
                expect=(6**b if D==0 else 2**a * 6**b * [2,3,5,8,13][r])
            assert m==expect,(n,s,m,expect)
        print("verified posets",n)
if __name__=='__main__':check_orders()
