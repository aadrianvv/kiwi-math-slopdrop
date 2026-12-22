import numpy as np, itertools, math, random
from fractions import Fraction as Fr
import sympy

def group(V):
    """V: list of d+1 integer vertices (length d). Returns (N, G as int array mod N, q list)."""
    d=len(V[0]); B=sympy.Matrix([[V[j][i] for j in range(d+1)] for i in range(d)]+[[1]*(d+1)])
    det=B.det()
    if det==0: return None
    Binv=B.inv()
    gens=[]
    for c in range(d+1):
        col=[Binv[r,c] for r in range(d+1)]
        gens.append(col)
    N=int(abs(det))
    # elements as tuples of ints mod N: g_i = frac * N
    gensI=[tuple(int((x*N)%N) for x in col) for col in gens]
    G={tuple([0]*(d+1))}
    frontier=list(G)
    while frontier:
        nf=[]
        for g in frontier:
            for h in gensI:
                e=tuple((a+b)%N for a,b in zip(g,h))
                if e not in G: G.add(e); nf.append(e)
        frontier=nf
    assert len(G)==N
    Garr=np.array(sorted(G),dtype=np.int64)
    q=[N//math.gcd(N,int(np.gcd.reduce(Garr[:,i]))) for i in range(d+1)]
    return N,Garr,q

def interior_points(V,N,Garr):
    d=len(V[0])
    m=(Garr>0).all(axis=1)&(Garr.sum(axis=1)==N)
    pts=[]
    for g in Garr[m]:
        p=[sum(Fr(int(g[i]),N)*V[i][j] for i in range(d+1)) for j in range(d)]
        assert all(x.denominator==1 for x in p)
        pts.append(tuple(int(x) for x in p))
    return pts

def affdim(pts):
    if len(pts)<=1: return 0
    M=np.array([[a-b for a,b in zip(p,pts[0])] for p in pts[1:]])
    return np.linalg.matrix_rank(M)

def mu_simplex(V,info=None, chunk=20000):
    if info is None: info=group(V)
    N,G,q=info
    d1=len(q)
    steps=[N//qi for qi in q]
    # iterate y with y_0=0
    ranges=[range(1)]+[range(qi) for qi in q[1:]]
    best=-1; bestY=None
    allY=itertools.product(*ranges)
    while True:
        blk=list(itertools.islice(allY,chunk))
        if not blk: break
        Y=np.array(blk,dtype=np.int64)*np.array(steps)
        # sums: for each y, min over g of sum((y+g)%N)
        tot=np.zeros((len(Y),len(G)),dtype=np.int64)
        for i in range(d1):
            tot+= (Y[:,i:i+1]+G[None,:,i])%N
        h=tot.min(axis=1)
        j=h.argmax()
        if h[j]>best: best=int(h[j]); bestY=Y[j]
    S=sum(Fr(1,qi) for qi in q)
    return S-1+Fr(best,N), bestY

def bound(d,k): return Fr(d-1,2)+Fr(1,k+1)

if __name__=="__main__":
    # sanity: M_k(0,0) etc
    k=3;K=k+1
    V=[(1,0,0),(0,1,0),(-1,-1,0),(0,0,K)]
    info=group(V); print(info[0],info[2],interior_points(V,info[0],info[1]),mu_simplex(V,info)[0],bound(3,k))
    V=[(1,0),(0,1),(-1,-1)]; info=group(V); print(mu_simplex(V,info)[0])
    V=[(0,0),(1,0),(0,1)]; info=group(V); print(mu_simplex(V,info)[0])
