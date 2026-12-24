"""Independent finite checks of the half-exponent construction.
Needs Python 3, NumPy and SymPy. Uses the full spare/marker reserve. No search
or randomness is required for Hamilton connectors: use consecutive shifts in
K_{q,q} with disjoint color ranges, as detailed below. The determinant replay
compresses the spare twin sets exactly, verifies the full resulting linear maps
and cross-checks their product against separate modular Gaussian eliminations.
"""
from itertools import product,combinations
from random import Random
from collections import Counter
from sympy import prevprime
import numpy as np

def E(i,j):
    assert i!=j
    return (min(i,j),max(i,j))

def connected(n,F):
    adj=[set() for _ in range(n)]
    for i,j in F: adj[i].add(j);adj[j].add(i)
    reach=set()
    stack=[0]
    while stack:
        v=stack.pop()
        if v not in reach: reach.add(v);stack.extend(adj[v])
    return len(reach)==n

def determinant(A,tau_bound):
    # Leading principal pivots, skip primes dividing any of those pivots.
    p=2**29
    M=1
    y=0
    while M<=tau_bound:
        p=int(prevprime(p))
        L=A%p
        z=1
        for i in range(len(L)):
            a=int(L[i,i])
            if not a: break
            z=z*a%p
            scale=(L[i+1:,i]*pow(a,-1,p))%p
            L[i+1:,i+1:]=(L[i+1:,i+1:]-scale[:,None]*L[i,i+1:])%p
        else:
            y+=M*(((z-y)*pow(M,-1,p))%p)
            M*=p
    assert 0<y<=tau_bound
    return y


def direct_mod(A,p):
    L=A%p
    z=1
    for i in range(len(L)):
        a=int(L[i,i])
        assert a
        z=z*a%p
        scale=(L[i+1:,i]*pow(a,-1,p))%p
        L[i+1:,i+1:]=(L[i+1:,i+1:]-scale[:,None]*L[i,i+1:])%p
    return z



def check(a,L,odd,bip,seeds):
    k=3**a
    s=k//3
    g=(k-1)//2
    b=g*s
    m=2*k*L
    r=100*k*k+odd
    n=m*k+r
    q=r//2
    nw=m+3*g # layer count including markers
    nv=nw*k
    X=list(product(range(3),repeat=a))
    forms=[v for v in X[1:] if next(w for w in v if w)==1]
    assert len(forms)==g
    colors=[np.array([sum(v*t for v,t in zip(x,u))%3 for x in X]) for u in forms]
    fibers=[[np.flatnonzero(z==j).tolist() for j in range(3)] for z in colors]
    basis=[np.ones(k,dtype=np.int64)]
    for z in colors: basis.extend([np.array([1,1,-2])[z],np.array([1,-1,0])[z]])
    assert len(basis)==k and np.linalg.matrix_rank(np.array(basis))==k
    for u,v in combinations(basis,2): assert u@v==0

    # class numbers: B_t=t, D_t=k+t; layers within each class in rank order.
    def left(i): return i*L
    def right(i): return (k+(i%k))*L
    U=0
    V=[right(2*j+1) for j in range(g)]
    endpoints=[U]+V
    T=[[m+3*j+t for t in range(3)] for j in range(g)]
    sides=[int(i>=k*L) for i in range(m)]+[0,1,0]*g
    ms=[[i*k+x for i in range(m,nw) if sides[i]==p for x in range(k)] for p in [0,1]]
    sp=[list(range(nv,nv+q-len(ms[0]))),list(range(nv+q-len(ms[0]),n))]
    assert [len(ms[i])+len(sp[i]) for i in (0,1)]==[q,q+odd]
    assert all(len(i)>0 for i in sp)
    # Label opposite sides of the non-main reserve so that matchings of shifts
    # 0,...,2b-1 cannot pair markers with markers, even at full order.
    aa=ms[0]+sp[0]
    bb=sp[1][:q-len(ms[1])]+ms[1]
    extra=n-1 if odd else None
    assert len(aa)==len(bb)==q and q>3*g*k+2*b

    # Actual adjacency on non-spares, plus the two spare-to-layer columns.
    side=np.repeat(sides,k)
    A=(side[:,None]!=side[None,:]).astype(np.int64) if bip else np.ones((nv,nv),dtype=np.int64)
    np.fill_diagonal(A,0)
    spare_adj=np.array([[int(i<m and i not in endpoints and (not bip or sides[i]!=p))
                       for p in (0,1)] for i in range(nw)],dtype=np.int64)
    spare_adj=np.repeat(spare_adj,k,axis=0)
    links=set()
    def cut(A,i,j,t=None,tw=False):
        assert E(i,j) not in links;links.add(E(i,j))
        assert sides[i]!=sides[j]
        for x,y in product(range(k),repeat=2):
            if t is not None:
                c=colors[t][x]
                if tw: c=(1,0,2)[c]
                if c!=colors[t][y]: continue
            u=i*k+x;v=j*k+y
            assert A[u,v]==A[v,u]==1
            A[u,v]=A[v,u]=0
    for t in range(k):
        for i in range(L):
            for j in range(L-i): cut(A,left(t)+i,right(t-1)+j)
    for j in range(g):
        st=[V[j]]+T[j]+[V[j]]
        for pos,(x,y) in enumerate(zip(st,st[1:])): cut(A,x,y,j,pos==3)
        cut(A,U,V[j])
    fixed_links=links.copy()
    # fixed connections for all b Hamilton cycles or paths
    connectors=[]
    used=set()
    for j,w in product(range(g),range(s)):
        z=len(connectors)
        closing=set()
        for c,i in product(range(3),range(s)):
            x=fibers[j][c][i]
            y=fibers[j][c][(i+w)%s]
            closing.add(E(V[j]*k+y,U*k+(x+1)%k))
        assert len(closing)==k and not used&closing
        u,v=min(closing) # U vertex first
        edges=closing-{(u,v)}
        R={E(aa[i],bb[(i+t)%q]) for t in [2*z,2*z+1] for i in range(q)}
        assert len(R)==2*q and not R&used
        # All edges in R touch a spare, so belong to the fixed deletion.
        assert all(y>=nv for x,y in R)
        cuts=[(aa[i],bb[(i+2*z+1)%q]) for i in range(q)]
        x,y=next((x,y) for x,y in cuts if min(x,y)>=nv and E(x,v) not in used and E(y,u) not in used)
        R.remove(E(x,y));R.update({E(x,v),E(y,u)})
        if odd:
            x,y=next((x,y) for x,y in cuts if E(x,y) in R and min(x,y)>=nv
                     and E(x,extra) not in used and E(y,extra) not in used)
            R.remove(E(x,y));R.add(E(x,extra))
            if not bip: R.add(E(y,extra))
        edges|=R
        assert not used&edges
        used|=edges
        connectors.append(edges)
    # G, H and the word assignments.
    all_taus=set(); host=None; degree=None
    for seed in seeds:
        rng=Random(seed)
        graph=A.copy();links=fixed_links.copy()
        paths=[];orders=[];P=set()
        for j in range(g):
            classes=[i for t in range(k) for i in [(-t)%k,k+(2*j-t)%k]]*L
            order=[None]*m
            for cls in range(2*k):
                pos=[i for i,x in enumerate(classes) if x==cls]
                labs=list(range(cls*L,(cls+1)*L))
                if 0 in pos: order[0]=labs.pop(0);pos.remove(0)
                if m-1 in pos: order[-1]=labs.pop(0);pos.remove(m-1)
                rng.shuffle(labs)
                for i,lab in zip(pos,labs): order[i]=lab
            assert order[0]==U and order[-1]==V[j] and sorted(order)==list(range(m))
            orders.append(order)
            for x,y in zip(order,order[1:]):
                assert (max(x,y)//L-min(x,y)//L)%k in (2*j,2*j+1)
                cut(graph,x,y,j)
            for w in range(s):
                matching=set()
                for i,(x,y) in enumerate(zip(order,order[1:])):
                    for f in fibers[j]:
                        for l in range(s):
                            u=x*k+f[l]
                            v=y*k+f[(l+(-w if i%2 else w))%s]
                            matching.add(E(u,v))
                            assert not graph[u,v] and A[u,v]
                assert len(matching)==(m-1)*k and not matching&(P|used)
                P|=matching
                paths.append(matching)
        assert len(P)==b*(m-1)*k
        assert len(paths)==len(connectors)==b
        for segment,conn in zip(paths,connectors):
            cycle=segment|conn
            assert connected(n,cycle)
            degrees=Counter(u for e in cycle for u in e)
            assert sorted(degrees.values())==([1,1]+[2]*(n-2) if odd and bip else [2]*n)
        fullhost=graph.copy()
        for x,y in P|used:
            if y<nv:
                assert not fullhost[x,y]
                fullhost[x,y]=fullhost[y,x]=1
            elif x<nv: assert not spare_adj[x,int(y>=sp[1][0])]
        if host is not None: assert np.array_equal(host,fullhost)
        else: host=fullhost

        # Laplacian cofactor. Remove a spare on the left. The rest of each side's
        # spares are twins with no internal edges, so the zero-sum complements
        # contribute the stated powers independently of the quotient determinant.
        sizes=np.array(list(map(len,sp)),dtype=np.int64)
        deg=graph.sum(1)+spare_adj@sizes
        if degree is None: degree=deg
        else: assert np.array_equal(degree,deg)
        ds=spare_adj.sum(0)
        sizes[0]-=1
        mat=np.block([[np.diag(deg)-graph,-spare_adj*sizes],[-spare_adj.T,np.diag(ds)]])
        product_det=1
        factors=[]
        for t,z in enumerate(basis):
            S=np.zeros((nv+2,nw+(2 if t==0 else 0)),dtype=np.int64)
            S[:nv,:nw]=np.kron(np.eye(nw,dtype=np.int64),z[:,None])
            rows=list(range(0,nv,k))
            if t==0:
                S[nv:,nw:]=np.eye(2,dtype=np.int64)
                rows.extend([nv,nv+1])
            M=mat@S
            R=M[rows,:] # every z is 1 on the zero tuple
            assert np.array_equal(M,S@R)
            integral=determinant(R,(2*n)**len(R))
            product_det*=integral
            if t:
                j=(t-1)//2
                marker=[i for i in range(m,nw) if i not in T[j]]
                for i in marker:
                    assert np.count_nonzero(R[i,:])==1
                    assert integral%int(R[i,i])==0
                    integral//=int(R[i,i])
                factors.append(integral)
        for p in (268435399,536870909):
            assert direct_mod(mat,p)==product_det%p
        tau=product_det*int(ds[0])**int(sizes[0]-1)*int(ds[1])**int(sizes[1]-1)
        assert 0<tau<=n**(n-2)
        # Verify the product rather than just individual divisibility.
        r0=tau
        for f in factors:
            assert r0%f==0
            r0//=f
        for j in range(g):
            fp,fm=factors[2*j:2*j+2]
            def digit(i):
                return int(deg[k*i])+(0 if bip else 1)
            h1,h2,h3=[digit(u) for u in T[j]]
            d0=h1*h2*h3-s*s*(h1+h3)
            beta=s*s*((h2*h3-s*s)+(h1*h2-s*s)+2*s*s)
            assert (fm-fp)%(4*s**4)==0
            old=(fm-fp)//(4*s**4)
            assert (fp+beta*old)%d0==0
            K=(fp+beta*old)//d0
            for i in range(m-1,-1,-1):
                val=(K+old-1)//old
                cls=orders[j][i]//L
                opts=[u for u in range(cls*L,(cls+1)*L) if digit(u)==val and (u==U)==(i==0)]
                assert opts==[orders[j][i]]
                assert (val*old-K)%(s*s)==0
                K,old=old,(val*old-K)//(s*s)
            assert (K,old)==(1,0)
        all_taus.add(tau)
        print('n',n,'bipartite',bip,'k',k,'b',b,'seed',seed,'tau bits',tau.bit_length(),flush=True)
    assert len(all_taus)==len(seeds)

if __name__=='__main__':
    for odd,bip in product((0,1),repeat=2):
        check(2,3,odd,bip,[3,7])
    print('All simultaneous-direction and Hamilton packing checks passed.')
