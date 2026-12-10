from itertools import product,combinations
from functools import lru_cache

def rim(parts):
    E=[];idx=0
    for s,t in parts:
        E+= [(j,j+1) for j in range(idx,idx+s-1)]
        if t:E.append((idx,idx+s-1))
        idx+=s
    return idx,E
def make_total(n,E):
    N=n+len(E)
    vm=[1<<i for i in range(n)]+[(1<<u)|(1<<v) for u,v in E]
    ge=set(tuple(sorted(e)) for e in E)
    A=[0]*N
    for i,j in combinations(range(N),2):
        hit=tuple(sorted((i,j))) in ge if j<n else bool(vm[i]&vm[j])
        if hit:A[i]|=1<<j;A[j]|=1<<i
    D=[]
    for i in range(N):
        s=A[i]|(1<<i)
        for j in range(N):
            if A[i]>>j&1:s|=A[j]
        D.append(s)
    return A,D

def exhaustive(n,E):
    A,D=make_total(n,E)
    N=len(A);full=(1<<N)-1
    assert all(D[i]|A[i]==D[i] for i in range(N))
    @lru_cache(None)
    def ind(s):
        if not s:return 0
        j=max((k for k in range(N) if s>>k&1),key=lambda k:(A[k]&s).bit_count())
        if not A[j]&s:return 1+ind(s^(1<<j))
        return max(ind(s^(1<<j)),1+ind(s&~((1<<j)|A[j])))
    a=ind(full)
    opt=a+1 # singleton color-2 assignment; at least one vertex outside maximum class
    def visit(s,c):
        nonlocal opt
        opt=max(opt,ind(full^c)+c.bit_count())
        while s:
            z=s&-s;s^=z
            visit(s&~D[z.bit_length()-1],c|z)
    rim_edge_ids=tuple(i for i,e in enumerate(E,start=n) if n-1 not in e)
    visit(sum(1<<i for i in rim_edge_ids),0)
    return N-opt+2

def formula(parts):
    n,E=rim(parts)
    a=b=I=0
    for s,t in parts:
        if t:a+=2*s//3;b+=s//3;I|=bool(s%3)
        else:a+=(2*s+1)//3;b+=(s+1)//3;I|=s%3!=1
    return n+2 if not E else 2*n+len(E)+3-a-b-I
cases=0
for parts in ([[(n,t)] for t in (False,True) for n in range(3,10)]
               +[[(n,False)] for n in (1,2)]
               +[[(n,False),(m,t)] for n,m,t in product(range(1,5),range(1,5),(False,True))
                 if not t or m>=3]
               +[[(3,True),(3,True),(2,False)],[(4,True),(2,False),(2,False)]]):
    n,E=rim(parts)
    ans=exhaustive(n+1,E+[(x,n) for x in range(n)])
    assert ans==formula(parts),(parts,ans,formula(parts))
    cases+=1

# Test the finite multipartite formula and exceptional equality under rim deletion.
pc=0
for r in range(2,5):
    for ns in product(range(1,4),repeat=r):
        if sum(ns)>8:continue
        L=[i for i in range(r) for _ in range(ns[i])]
        N=len(L);E=[(i,j) for i,j in combinations(range(N),2) if L[i]!=L[j]]
        A,D=make_total(N,E)
        assert all(m==(1<<len(A))-1 for m in D)
        # Direct total-independence enumeration over base-independent vertex subsets and matchings.
        @lru_cache(None)
        def nu(mask):
            if not mask:return 0
            x=(mask&-mask).bit_length()-1; rem=mask^(1<<x)
            opt=nu(rem)
            for y in range(x+1,N):
                if rem>>y&1 and L[x]!=L[y]:opt=max(opt,1+nu(rem^(1<<y)))
            return opt
        alpha=0
        for S in range(1<<N):
            if len({L[i] for i in range(N) if S>>i&1})<=1:
                alpha=max(alpha,S.bit_count()+nu(((1<<N)-1)^S))
        a,b=sorted(ns,reverse=True)[:2]
        assert alpha==min((N+a)//2,N-b)
        pc+=1
print(f'{cases} cone packing optimizations and {pc} complete multipartite independence checks')
