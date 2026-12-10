from itertools import combinations
from functools import lru_cache
from random import Random

@lru_cache(None)
def tables(t,r):
    Z=(0,)*t
    def add(a,b):
        return tuple(min(r,u+v) for u,v in zip(a,b))
    def shift(a): return a[1:]+(0,)
    U=[tuple(min(r,max(t-i-j,0)) for i in range(t)) for j in range(t)]
    live={Z}
    todo=[Z]
    for a in todo:
        for b in U:
            c=add(a,b)
            if c not in live:
                live.add(c);todo.append(c)
    M=len(todo)
    idx={a:i for i,a in enumerate(todo)}
    A=[[idx[add(a,b)] for b in todo] for a in todo]
    S=[idx[shift(a)] for a in todo]
    return todo,A,S,idx[U[0]]

def dp(g,t,r):
    P,plus,shift,unit=tables(t,r)
    m=len(P)
    INF=10**9
    def solve(v,p):
        D=[[INF]*m for _ in P]
        for x in range(m):
            D[x][unit]=1
            if P[x][0]==r: D[x][0]=0
        for w in g[v]:
            if w==p: continue
            R=solve(w,v)
            F=[[INF]*m for _ in P]
            for a in range(m):
                for b in range(m):
                    F[a][shift[b]]=min(F[a][shift[b]],R[shift[a]][b])
            E=[[INF]*m for _ in P]
            for i in range(m):
                for a in range(m):
                    for b in range(m):
                        o=plus[a][b]
                        E[i][o]=min(E[i][o],D[plus[i][b]][a]+F[plus[i][a]][b])
            D=E
        return D
    return min(solve(0,-1)[0])

def brute(g,t,r):
    n=len(g); W=[]
    for a in range(n):
        d={a:0}; todo=[a]
        for v in todo:
            for w in g[v]:
                if w not in d:
                    d[w]=d[v]+1;todo.append(w)
        W.append([max(0,t-d[v]) for v in range(n)])
    for k in range(1,n+1):
        for S in combinations(range(n),k):
            if all(sum(W[u][v] for u in S)>=r for v in range(n)):
                return k

rng=Random(8823)
cases=0
for n in range(1,11):
    for j in range(18):
        g=[[] for _ in range(n)]
        for v in range(1,n):
            u=(0 if j==0 else v-1 if j==1 else rng.randrange(v))
            g[u].append(v);g[v].append(u)
        for t,r in [(1,1),(2,1),(2,2),(3,1),(3,2),(3,3),(4,2),(4,3),(4,4),(5,3),(6,2)]:
            x,y=dp(g,t,r),brute(g,t,r)
            assert x==y, (g,t,r,x,y)
            cases+=1
print(cases,'exact independent subset-enumeration comparisons passed')
