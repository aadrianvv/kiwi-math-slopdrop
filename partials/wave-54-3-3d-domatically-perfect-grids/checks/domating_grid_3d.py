#!/usr/bin/env python3
from itertools import product,combinations_with_replacement
from math import prod
from functools import lru_cache
from importlib.machinery import SourceFileLoader
T=SourceFileLoader('tiles', __file__.replace('domating_grid_3d.py','domating-grid-tiles.py')).load_module().DOMINATING_TILES

def vertices(a):
    V=tuple(product(*map(range,a)))
    return V,{v:i for i,v in enumerate(V)}

def nbhd(V,J):
    N=[]
    for i,v in enumerate(V):
        b=1<<i
        for p in range(len(v)):
            for d in (-1,1):
                u=list(v);u[p]+=d;u=tuple(u)
                if u in J:b|=1<<J[u]
        N.append(b)
    return N

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def lower(N,t):
    @lru_cache(None)
    def f(U,t):
        if not U:return True
        if not t or U.bit_count()>t*max((U&n).bit_count() for n in N):return False
        u=min(bits(U),key=lambda j:(N[j].bit_count(),
                   -min((N[v]&U).bit_count() for v in bits(N[j]))))
        return any(f(U&~N[v],t-1) for v in bits(N[u]))
    ans=f((1<<len(N))-1,t)
    return ans,f.cache_info().currsize

if __name__=='__main__':
    expected=(set(combinations_with_replacement((3,4,5),3))
        |{(2,b,c) for b,c in combinations_with_replacement((3,4,5),2)}
        |{(2,4,c) for c in (6,7,8,9)})
    assert set(T)==expected
    for a,S in sorted(T.items()):
        V,J=vertices(a); N=nbhd(V,J); D=[tuple(map(int,s)) for s in S.split()]
        assert len(set(D))==len(D)
        B=sum(1<<J[v] for v in D)
        assert all(N0&B for N0 in N)
        assert 4*len(D)<=prod(a)
        if a not in {(2,3,4),(2,4,4),(2,4,5)}: assert 4*len(D)<prod(a)
    for a,cols in {
          (2,3,4):'013023210130321210033212',
          (2,4,4):'01202331133202103123200110023213',
          (2,4,5):'0102023213212120303032331101023030312121',
          }.items():
        V,J=vertices(a);N=nbhd(V,J)
        assert len(cols)==len(V)
        assert all({cols[i] for i in bits(N0)}==set('0123') for N0 in N)
        ans,states=lower(N,len(V)//4-1)
        assert not ans
        print(a, 'exact gamma',len(V)//4,'exact domatic 4, lower-bound states',states)
    print(len(T),'literal dominating tiles and all three exact lower-bound replays passed')
