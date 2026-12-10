"""Path-level replay of the refined weight-preserving positive bijection."""
from itertools import permutations, combinations

def obj(V,E):
    return tuple(sorted(V)), frozenset(E)

EMPTY=obj((),())
def all_vertices(parts):
    return set().union(*(set(P[0]) for P in parts))
def restrict(P,V):
    V=set(V)
    return obj(V,((u,v) for u,v in P[1] if u in V and v in V))
def split_scc(P):
    V,E=P; reach={i:{i}|{v for u,v in E if u==i} for i in V}
    for i in V:
        for j in V:
            if i in reach[j]: reach[j]|=reach[i]
    todo=set(V); out=[]
    while todo:
        a=min(todo); C={b for b in todo if a in reach[b] and b in reach[a]}
        todo-=C; out.append(restrict(P,C))
    return out
def cross_bits(V,W,F):
    V,W=set(V),set(W)
    return frozenset((i,j) for i,j in F if (i in V and j in W) or (i in W and j in V))
def pair(u,v):
    return min(u,v),max(u,v)
def sort_parts(C):
    return tuple(sorted(C,key=lambda P:P[0]))

# Decorated tournament is stored as the graph obtained by inverse pair encoding.
def tour(D):
    V,E=D
    return obj(V,((j,i) if (j,i) in E else (i,j) for i,j in combinations(V,2)))
def join_tour(T,D,F):
    V=tuple(sorted(T[0]+D[0]))
    orient=tour(T)[1]|tour(D)[1]|{(v,w) for v in T[0] for w in D[0]}
    dec={(i,j) for i,j in (T[1]|D[1]) if i<j}|set(F)
    E={(u,v) for u,v in orient if u>v}|dec
    return obj(V,E)
def first_tour(D):
    T=tour(D); chunks=split_scc(T)
    first=next(P for P in chunks if all(not (v,u) in T[1] for u in P[0] for v in D[0] if v not in P[0]))
    V=set(first[0]); W=set(D[0])-V
    F=cross_bits(V,W,((i,j) for i,j in D[1] if i<j))
    return restrict(D,V),restrict(D,W),F

# Braid state for (1−T)⋆D⋆K. Cross bits form one unordered-pair set.
def left(M):
    T,D,K,F=M
    if not T[0] and not D[0]: return None
    if T[0]:
        B=cross_bits(T[0],D[0],F)
        return EMPTY,join_tour(T,D,B),K,F-B
    U,V,B=first_tour(D)
    return U,V,K,F|B
def right(M):
    T,D,K,F=M
    if not K and not D[0]: return None
    Kverts=all_vertices(K); Dverts=set(D[0]); W=Kverts|Dverts
    external=cross_bits(T[0],W,F)
    E=set(D[1]).union(*(P[1] for P in K))
    E|={(i,j) for i in Dverts for j in Kverts if (pair(i,j) in F)==(i<j)}
    P=obj(W,E); scc=split_scc(P)
    src=next(C for C in scc if not any(i in C[0] and j not in C[0] for i,j in E))
    KK=set(K)
    KK.symmetric_difference_update({src})
    K2=all_vertices(KK); D2=W-K2
    newbits={pair(i,j) for i in D2 for j in K2 if ((i,j) in E)==(i<j)}
    return T,restrict(P,D2),sort_parts(KK),external|newbits
def equiv(side,A):
    """Match endpoints of K - (1−T), including same-side endpoint pairs."""
    P=(EMPTY,EMPTY,A,frozenset()) if side=="K" else (A,EMPTY,(),frozenset())
    f=right if side=="K" else left
    seen=set()
    while (P,f) not in seen:
        seen.add((P,f))
        Q=f(P)
        if Q is None:
            T,D,K,F=P
            return ("T",T) if f is right else ("K",K)
        assert f(Q)==P
        P,f=Q,left if f is right else right
    raise AssertionError("cycle from endpoint")

def endpoint_matching(tag,S,Z,r):
    # Edge 1: match S•K with T•, via pointing K ≃ (1−T).
    if tag=="B":
        K=sort_parts((S,)+Z)
        v,A=equiv("K",K)
    else:
        v,A=equiv("T",S)
    if v=="T": return ("C",A,None)
    U=next(P for P in A if r in P[0])
    return ("B",U,tuple(P for P in A if P!=U))

def middle_matching(tag,S,Z):
    # Edge 2: match S•K to S•(1−T).
    v,A=equiv("K" if tag=="B" else "T",Z)
    return ("B" if v=="K" else "A",S,A)

def cancellation(T,seq):
    if T[0]: return EMPTY,(T,)+seq
    if seq: return seq[0],seq[1:]
    return None

def match(D=None,cycles=None):
    if D is not None:
        r=min(D[0]); state=("A",D,EMPTY,()); edge=2
    else:
        T,*seq=cycles; r=min(all_vertices(cycles)); state=("C",T,None,tuple(seq)); edge=1
    visited=set()
    while (state,edge) not in visited:
        visited.add((state,edge))
        tag,S,Z,L=state
        if edge==0:
            swapped=cancellation(Z,L)
            if swapped is None: return S
            zz,ll=swapped
            state=("A",S,zz,ll);edge=2
        elif edge==1:
            t,s,z=endpoint_matching(tag,S,Z,r)
            state=(t,s,z,L)
            if t=="C": return (s,)+L
            edge=2
        else:
            t,s,z=middle_matching(tag,S,Z)
            state=(t,s,z,L)
            edge=0 if t=="A" else 1
    raise AssertionError("cycle while cancelling")

def weight(P):
    return sum(1 if i<j else -1 for i,j in P[1])

def all_digraphs(n):
    V=tuple(range(n)); E=[(i,j) for i in V for j in V if i!=j]
    for b in range(1<<len(E)):
        yield obj(V,(e for j,e in enumerate(E) if b>>j&1))

if __name__=="__main__":
    for n in range(1,5):
        outputs=set()
        for P in all_digraphs(n):
            if len(split_scc(P))!=1: continue
            cycle=match(D=P)
            assert cycle not in outputs
            assert 0 in cycle[0][0]
            assert all(len(split_scc(tour(G)))==1 for G in cycle)
            assert weight(P)==sum(map(weight,cycle))
            assert match(cycles=cycle)==P,(P,cycle)
            outputs.add(cycle)
        print(n,len(outputs),flush=True)
    from random import Random
    gen=Random(20261206)
    for n in range(5,9):
        V=tuple(range(n)); E=[(i,j) for i in V for j in V if i!=j]
        tried=0
        while tried<64:
            P=obj(V,(e for e in E if gen.randrange(2)))
            if len(split_scc(P))!=1: continue
            cycle=match(D=P)
            assert match(cycles=cycle)==P
            assert 0 in cycle[0][0]
            assert all(len(split_scc(tour(G)))==1 for G in cycle)
            assert weight(P)==sum(map(weight,cycle))
            tried+=1
        print(n,"sample",tried,flush=True)
