from itertools import combinations, permutations
from math import comb
from bisect import bisect_left

def band(n, e):
    return [c for c in range(1,n+1) if all(
        (c-1)*min(a,n)<=v-a<=n*(c-1)+(n-c)*max(a-2,0)
        for a,v in enumerate(e,1))]

def count(n):
    M=n*(n-1)
    def F(c,d):
        f=[1]+[0]*M
        for a in range(1,n+2):
            lo=(c-1)*min(a,n); hi=n*(d-1)+(n-d)*max(a-2,0)
            s=0; g=[]
            for t,x in enumerate(f):
                s+=x;g.append(s if lo<=t<=hi else 0)
            f=g
        return sum(f)
    return sum(F(c,c) for c in range(1,n+1))-sum(F(c+1,c) for c in range(1,n))

def construct(n,e,c):
    other=iter([(i,b) for a,z in [(1,c),(c+1,n+1)]
                for i in range(1,n+1) for b in range(a,z)])
    pins={v:(i,c) for i,v in enumerate(e,1)}
    ps=[pins[x] if x in pins else next(other) for x in range(1,n*n+2)]
    vals={p:j for j,p in enumerate(sorted(ps,key=lambda p:(-p[1],p[0])),1)}
    return [vals[p] for p in ps]

def monotone_length(p):
    tails=[]
    for x in p:
        i=bisect_left(tails,x)
        if i==len(tails):tails.append(x)
        else:tails[i]=x
    return len(tails)

def increasing_subseq(p):
    # Number and positions of longest increasing subsequences, exact.
    L=[];C=[];P=[]
    for j,x in enumerate(p):
        cand=[i for i in range(j) if p[i]<x]
        ell=max([L[i] for i in cand],default=0)
        cand=[i for i in cand if L[i]==ell]
        L.append(ell+1);C.append(sum(C[i] for i in cand) if cand else 1)
        P.append((P[cand[0]] if cand else ())+ (j+1,))
    end=[i for i in range(len(p)) if L[i]==max(L)]
    return max(L),sum(C[i] for i in end),P[end[0]]

def position_extensions(n,c):
    # Independent exhaustive enumeration of words of column IDs with
    # row-wise grid precedence, exact using only integer heights.
    capa=tuple(n+(j==c) for j in range(1,n+1))
    seen=set()
    def dfs(h,pins):
        if h==capa:
            seen.add(pins);return
        for j,k in enumerate(h,1):
            i=k+1
            if i>capa[j-1]:continue
            if j>1 and h[j-2]<min(i,n):continue
            if j>c and h[c-1]<i+1:continue
            dfs(h[:j-1]+(i,)+h[j:],pins+((sum(h)+1,) if j==c else ()))
    dfs((0,)*n,())
    return seen

for n in range(1,6):
    predicted={e for e in combinations(range(1,n*n+2),n+1) if band(n,e)}
    assert len(predicted)==count(n)
    for e in predicted:
        for c in band(n,e):
            p=construct(n,e,c)
            assert increasing_subseq(p)==(n+1,1,e)
            assert monotone_length([-x for x in p])==n
    if n<=4:
        ext=set().union(*(position_extensions(n,c) for c in range(1,n+1)))
        assert predicted==ext
    print(n,len(predicted),'accepted of',comb(n*n+1,n+1),flush=True)

print('n=1..20:', [count(n) for n in range(1,21)])
