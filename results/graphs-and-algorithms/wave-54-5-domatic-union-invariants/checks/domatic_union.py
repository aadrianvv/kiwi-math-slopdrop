#!/usr/bin/env python3
from functools import lru_cache
from itertools import combinations_with_replacement

def minimax_graph(N,k,a_first):
    goal=(1<<k)-1
    n=len(N)
    @lru_cache(None)
    def f(P,A):
        # mask of colors absent around each vertex is tracked independently.
        free=[i for i in range(n) if P[i]<0]
        if any(all(P[j]>=0 for j in ne) and
               len({P[j] for j in ne})<k for ne in N):
            return False
        if not free:return True
        options=(f(P[:i]+(c,)+P[i+1:],not A) for i in free for c in range(k))
        return any(options) if A else all(options)
    return f((-1,)*n,a_first)

def clique_pile(sizes,k,A):
    @lru_cache(None)
    def f(S,A):
        if any(r==0 and c<k for r,c in S):return False
        if all(c>=k for r,c in S):return True
        def options():
            for i,(r,c) in enumerate(S):
                if not r:continue
                for c2 in sorted({c+(c<k)} if c==0 else {c,c+(c<k)}):
                    L=list(S); L[i]=(r-1,c2)
                    yield f(tuple(sorted(L)),not A)
        return any(options()) if A else all(options())
    return f(tuple(sorted((s,0) for s in sizes)),A)

def pred(s,k,a):
    low=2*k-2
    return min(s)>=low and (low not in s or sum(x for x in s if x>low)%2==int(a))

def graph(xsizes,kind):
    c,t=xsizes
    N=[set() for _ in range(c+t)]
    for j in range(c):
        N[j]=set(range(c))
    for j in range(c,c+t):
        if kind=='clique': N[j]=set(range(c,c+t))
        elif j<c+t//2: N[j]={j}|set(range(c+t//2,c+t))
        else:N[j]={j}|set(range(c,c+t//2))
    return list(map(tuple,N))

if __name__=='__main__':
    total=0
    for p in range(1,5):
        for sizes in combinations_with_replacement(range(1,8),p):
            if sum(sizes)>15:continue
            for k in range(1,5):
                for a in (True,False):
                    assert clique_pile(sizes,k,a)==pred(sizes,k,a),(sizes,k,a)
                    total+=1
    for h,ba,bb in [(graph((2,3),'clique'),True,False),
                    (graph((2,6),'bipartite'),False,True)]:
        assert minimax_graph(h,2,True)==ba
        assert minimax_graph(h,2,False)==bb
    print(total,'exact pile comparisons and all four smallest literal union outcomes passed')
