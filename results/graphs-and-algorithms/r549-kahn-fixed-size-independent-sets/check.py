"""Optional exact replay for the Kahn residual-state inequalities.
Python 3 standard library. No floating point, no proof search. Each envelope
is multiplied by d; all operations are on integer polynomial coefficients.
"""
from math import comb
from itertools import combinations
from functools import lru_cache

def polynomial_checks(D=30):
    states=coeffs=rollovers=shorts=neg=0
    for d in range(1,D+1):
        # P_{m,j}=sum_h binom(j,h) 2^h (-1)^(j-h) u^(m-d*(j-h)).
        # Compute directly without using the proposed derivative recursion.
        @lru_cache(None)
        def P(m,j):
            assert 0<=j*d<=m
            return tuple(sum(comb(j,h)*2**h*(-1)**(j-h)*comb(m-d*(j-h),i)
                             for h in range(j+1)) for i in range(m+1))
        def H(m,x):
            # d times the proposed value
            assert -d<=x<=m
            if x<0:
                return [(d+x)*a-x*comb(m-d,i) for i,a in enumerate(P(m,0))]
            j,r=divmod(x,d)
            if r==0:return [d*a for a in P(m,j)]
            if (j+1)*d<=m:
                return [(d-r)*a+r*b for a,b in zip(P(m,j),P(m,j+1))]
            return [(d+2*r)*a-2*r*b for a,b in zip(P(m,j),P(m,j-1))]
        prev=None
        for m in range(d,6*d+2):
            h={x:H(m,x) for x in range(-d,m+1)}
            for x in range(-d,m+1):
                assert h[x][0]==d and min(h[x])>=0
                if x<0:
                    assert all(v>=d*comb(m+x,t) for t,v in enumerate(h[x]))
                    neg+=1
                if x>-d:
                    assert all(a>=b for a,b in zip(h[x],h[x-1]))
                if x>-d+1:
                    assert all(a+c>=2*b for a,b,c in zip(h[x],h[x-1],h[x-2]))
            if m==d:
                for x in range(m+1):
                    assert all(h[x][t]==(m+x)*comb(m,t) for t in range(1,m+1))
            else:
                for x in range(m+1):
                    states+=1
                    low=prev[x-d]
                    high=prev[x] if x<m else [0]*m
                    for t in range(1,m+1):
                        delta=t*h[x][t]-(m-x)*high[t-1]-2*x*low[t-1]
                        assert delta>=0,(m,d,x,t,delta)
                        if x%d==0:assert delta==0
                    coeffs+=m
                    if m%d==0 and m-d<x<m:rollovers+=1
                    if m%d and x>(m//d)*d:shorts+=1
            prev=h
    print('Envelope states:',states,'derivative coefficients:',coeffs,
          'rollover interiors:',rollovers,'short-interval states:',shorts,
          'negative extension states:',neg,flush=True)

def regular_graphs(n,d):
    # Expose the rows in vertex order; each labeled graph occurs once.
    adj=[0]*n
    def dfs(v):
        if v==n:
            yield tuple(adj);return
        missing=d-adj[v].bit_count()
        options=[i for i in range(v+1,n) if adj[i].bit_count()<d]
        for other in combinations(options,missing):
            for i in other:
                adj[v]|=1<<i;adj[i]|=1<<v
            if all(0<=d-adj[i].bit_count()<=n-v-2 for i in range(v+1,n)):
                yield from dfs(v+1)
            for i in other:
                adj[v]^=1<<i;adj[i]^=1<<v
    yield from dfs(0)

def check_graph(adj,d):
    n=len(adj);m=n//2
    full=(1<<n)-1
    assert all(not a&(1<<u) and a.bit_count()==d and
               all((a>>v)&1==(adj[v]>>u)&1 for v in range(n))
               for u,a in enumerate(adj))
    def union(U):
        ans=0
        while U:
            v=U&-U;U-=v
            ans|=adj[v.bit_length()-1]
        return ans
    def edges(U):
        return sum((a&U).bit_count() for v,a in enumerate(adj) if U>>v&1)//2
    triangle=any(edges(a) for a in adj)
    Kdd=all((adj[i]&adj[j]).bit_count() in (0,d) for i in range(n) for j in range(i))
    actual=[0]*(m+1)
    for U in range(1<<n):
        N=union(U)
        if N&U:continue
        s=U.bit_count()
        R=full^U^N
        x=R.bit_count()-(m-s)
        assert edges(R)==d*x+edges(N)
        actual[s]+=1
    b=n//(2*d)
    for t,c in enumerate(actual):
        goal=sum(comb(b,j)*2**j*(-1)**(b-j)*comb(j*d,t) for j in range(b+1))
        assert c<=goal
        assert (c==goal)==(t<=2 or (t==3 and not triangle) or Kdd)
    return sum(actual)

def graph_checks():
    count=total=0
    for n,d,want in [(4,1,3),(4,2,3),(6,3,70),(8,2,3507),(8,4,19355)]:
        got=0
        for adj in regular_graphs(n,d):
            total+=check_graph(adj,d);got+=1
        assert got==want,(n,d,got,want)
        count+=got
    # More than one Kdd block and d>2.
    for n,d in [(12,3),(16,4)]:
        b=n//(2*d)
        for steps in combinations(range(1,n//2),d//2):
            moves={s for a in steps for s in (-a,a)}
            if d%2:moves.add(n//2)
            adj=tuple(sum(1<<((i+j)%n) for j in moves) for i in range(n))
            total+=check_graph(adj,d);count+=1
        adj=tuple(sum(1<<j for j in range(n) if i//(2*d)==j//(2*d) and i//d!=j//d)
                  for i in range(n))
        total+=check_graph(adj,d);count+=1
    print('Regular graphs:',count,'independent exposure states:',total,flush=True)

if __name__=='__main__':
    polynomial_checks()
    graph_checks()
