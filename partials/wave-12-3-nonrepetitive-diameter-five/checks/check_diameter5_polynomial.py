"""Verification campaign (2026-12): replay of the diameter <= 5 formula in PROOF.md.

For every tree of diameter at most 5 and order at most MAXN (default 9), computes
(i) the formula of PROOF.md (sum over special blocks S_L, S_R and set partitions of the
remaining branches) and (ii) the nonrepetitive colouring polynomial by brute force: validity
of a colouring depends only on its partition into colour classes, so P(z) = sum over
nonrepetitive set partitions of the vertices of the falling factorial (z)_{#blocks}; every path
with an even number of vertices (a tree path is unique) is tested. Asserts equality of the two
polynomials. Dependencies: networkx, sympy. Runtime: about 5 s for MAXN=9, 40 s for 10.
Usage: python3 check_diameter5_polynomial.py [MAXN]
"""
import sys, itertools, networkx as nx, sympy as sp
z=sp.symbols('z')
def set_partitions(items):
    items=list(items)
    if not items: yield []; return
    first,rest=items[0],items[1:]
    for p in set_partitions(rest):
        for i in range(len(p)):
            yield p[:i]+[[first]+p[i]]+p[i+1:]
        yield [[first]]+p
def even_paths(T):
    paths=[]
    for u in T:
        for v in T:
            if u<v:
                P=nx.shortest_path(T,u,v)
                if len(P)%2==0: paths.append(P)
    return paths
def brute(T):
    V=list(T); paths=even_paths(T); cnt={}
    for part in set_partitions(V):
        col={v:i for i,B in enumerate(part) for v in B}
        ok=True
        for P in paths:
            h=len(P)//2
            if all(col[P[i]]==col[P[i+h]] for i in range(h)): ok=False;break
        if ok: cnt[len(part)]=cnt.get(len(part),0)+1
    return sp.expand(sum(c*sp.ff(z,k) for k,c in cnt.items()))
def formula(T):
    n=T.number_of_nodes()
    if n==1: return z
    # centre edge
    ecc=nx.eccentricity(T); D=max(ecc.values()); cen=[v for v in T if ecc[v]==min(ecc.values())]
    if len(cen)==2: a,b=cen
    else: a=cen[0]; b=next(iter(T[a]))
    Tc=T.copy(); Tc.remove_edge(a,b)
    sideA=nx.node_connected_component(Tc,a)
    for v in T:
        assert nx.shortest_path_length(T,v,a if v in sideA else b)<=2
    L=[v for v in T[a] if v!=b]; R=[v for v in T[b] if v!=a]
    d={i:sum(1 for w in T[i] if w not in (a,b)) for i in L+R}
    for i in L+R:
        for w in T[i]:
            if w not in (a,b): assert T.degree(w)==1
    tot=0
    def subsets(S):
        for r in range(len(S)+1):
            for c in itertools.combinations(S,r): yield list(c)
    for SL in subsets(L):
        for SR in subsets(R):
            if SL and SR: continue
            rest=[i for i in L+R if i not in SL and i not in SR]
            for P in set_partitions(rest):
                term=sp.ff(z-2,len(P))*(z-2)**sum(d[i] for i in SL+SR)
                for C in P:
                    aC=sum(1 for i in C if i in L); bC=len(C)-aC
                    l=sum(d[i] for i in C if i in L); r=sum(d[i] for i in C if i in R)
                    X=z-1-(1 if aC>=2 else 0); Y=z-1-(1 if bC>=2 else 0)
                    term*=(X-1)**l*Y**r+X**l*(Y-1)**r-(X-1)**l*(Y-1)**r
                tot+=term
    return sp.expand(z*(z-1)*tot)
maxn=int(sys.argv[1]) if len(sys.argv)>1 else 9; cnt=0
for n in range(1,maxn+1):
    for T in nx.nonisomorphic_trees(n) if n>1 else [nx.empty_graph(1)]:
        if n>1 and nx.diameter(T)>5: continue
        f=formula(T); g=brute(T)
        assert sp.expand(f-g)==0,(n,sorted(T.edges()),f,g)
        cnt+=1
    print('n =',n,'trees checked so far:',cnt,flush=True)
print('all',cnt,'trees of diameter <= 5 and order <=',maxn,': formula == brute-force polynomial')
