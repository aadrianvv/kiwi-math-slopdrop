"""Finite checks for the edge-budget corollary; requires Python >=3.10."""
from itertools import combinations
from math import comb
from functools import lru_cache

@lru_cache(None)
def P(m,j,d,t):
    assert m>=j*d
    return sum((-1)**(j-i)*2**i*comb(j,i)*comb(m-d*(j-i),t)
               for i in range(j+1))

def inspect(adj,d):
    n=len(adj)
    degree=[x.bit_count() for x in adj]
    e=sum(degree)//2
    assert max(degree,default=0)<=d
    actual=[0]*(n+1)
    N=[0]*(1<<n)
    for S in range(1<<n):
        if S:
            x=S&-S
            N[S]=N[S-x]|adj[x.bit_length()-1]
        if not S&N[S]:
            actual[S.bit_count()]+=1
    theta=any(adj[j]&adj[i] for i in range(n) for j in range(i) if adj[i]>>j&1)
    pure=all(a in (0,d) for a in degree)
    extremal=pure and all((adj[i]&adj[j]).bit_count() in (0,d)
                           for i in range(n) for j in range(i))
    for a in range(e//d+1):
        m=n-a
        j,y=divmod(a,d)
        for t,v in enumerate(actual):
            if m<d:
                if t:assert m*v<=n*comb(m,t)
            else:
                upper=d*P(m,j,d,t)
                if y and (j+1)*d<=m:
                    upper+=y*(P(m,j+1,d,t)-P(m,j,d,t))
                elif y:
                    upper+=2*y*(P(m,j,d,t)-P(m,j-1,d,t))
                assert d*v<=upper
            if not y and t<=m:
                equal=(t<2 or (e==a*d and (t==2 or
                    (t==3 and pure and not theta) or extremal)))
                assert (v==P(m,j,d,t))==equal
        if a>=d:assert actual[m]<=2**j
    return e//d+1

def exhaustive():
    graphs=pairs=budgets=0
    for n in range(1,7):
        edges=list(combinations(range(n),2))
        for mask in range(1<<len(edges)):
            adj=[0]*n
            for bit,(i,j) in enumerate(edges):
                if mask>>bit&1:
                    adj[i]|=1<<j
                    adj[j]|=1<<i
            graphs+=1
            for d in range(max(1,max(a.bit_count() for a in adj)),n+2):
                pairs+=1
                budgets+=inspect(adj,d)
    print('All labeled graphs n=1..6:',graphs,'degree caps:',pairs,
          'integer budget tests:',budgets)

def examples():
    tested=0
    for d in range(1,6):
        for a in range(d,9):
            k,s=divmod(a,d)
            n=2*a+1
            adj=[0]*n
            offset=0
            for size in [d]*(k-1)+[d+s]:
                for i in range(size):
                    for h in range(d):
                        u=offset+i
                        v=offset+size+(i+h)%size
                        adj[u]|=1<<v
                        adj[v]|=1<<u
                offset+=2*size
            assert inspect(adj,d)==a+1
            count=0
            for U in combinations(range(n),n-a):
                mask=sum(1<<i for i in U)
                count+=not any(adj[i]&mask for i in U)
            assert count==2**k
            tested+=1
    print('Endpoint constructions:',tested)

if __name__=='__main__':
    exhaustive()
    examples()
