import sys, itertools, functools
n=int(sys.argv[1]); N=2*n
@functools.lru_cache(None)
def M(a,b):
    if a>=b: return [()]
    return [((a,k),)+x+y for k in range(a+1,b,2) for x in M(a+1,k) for y in M(k+1,b)]
out=set()
for m in M(0,N):
    U={}; 
    for a,b in m: U[a]=b;U[b]=a
    L={N-1-a:N-1-b for a,b in U.items()}
    # walk
    s=0; seq=[]; x=s
    while True:
        seq.append(x); y=U[x]; seq.append(y); x=L[y]
        if x==s: break
    if len(seq)!=N: continue
    val=lambda p: p-n+1 if p>=n else p-n   # ±1..±n
    v=[val(p) for p in seq]; # starts with an upper arc at index0
    assert all(v[i+n]==-v[i] for i in range(n))
    # even start positions keep first arc upper; use all even rotations
    for r in range(0,N,2):
        w=[v[(r+i)%N] for i in range(n)]
        for S in itertools.combinations(range(n),4):
            c,a,b,d=[w[i] for i in S]
            if S[0]!=0 : continue     # normalise: c first
            if 0<d<c<b<a: out.add((tuple(w),S))
        # odd start would make first arc lower: reflect y -> handled by mirrored patterns
    # reflected copy (y->-y): lower first; equivalent to odd starts of v read with arcs swapped
    for r in range(1,N,2):
        w=[v[(r+i)%N] for i in range(n)]
        for S in itertools.combinations(range(n),4):
            c,a,b,d=[w[i] for i in S]
            if S[0]!=0: continue
            if 0<d<c<b<a: out.add((tuple(w),S))
out=sorted(out)
open(f'pat{n}c.txt','w').write("\n".join(" ".join(map(str,list(p)+list(s))) for p,s in out)+"\n")
print(n,len(out))
