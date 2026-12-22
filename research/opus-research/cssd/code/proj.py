import itertools, math, numpy as np, sympy
from fractions import Fraction as Fr
from poly import facets, lattice_points

def unimod_to_last(u):
    """integer unimodular matrix M (sympy) with M*u = e_d"""
    d=len(u)
    # build basis with u as last column via Smith/Hermite: extend u to unimodular matrix B, then M=B^{-1}
    # use extended gcd column operations
    B=sympy.eye(d)
    v=list(u)
    # reduce v to e_d by unimodular row ops R: R v = e_d ; return R
    R=sympy.eye(d); v=sympy.Matrix(v)
    while True:
        nz=[i for i in range(d) if v[i]!=0]
        if len(nz)==1:
            i=nz[0]
            if v[i]<0:
                R[i,:]=-R[i,:]; v[i]=-v[i]
            assert v[i]==1
            if i!=d-1:
                R.row_swap(i,d-1); v.row_swap(i,d-1)
            return R
        # pick smallest abs nonzero
        i=min(nz,key=lambda j:abs(v[j]))
        for j in nz:
            if j!=i:
                q=v[j]//v[i]
                R[j,:]=R[j,:]-q*R[i,:]; v[j]=v[j]-q*v[i]

def project(verts,u):
    R=unimod_to_last(u)
    P=[tuple(int(x) for x in (R*sympy.Matrix(v))[:-1]) for v in verts]
    return P

def num_interior(pts):
    d=len(pts[0])
    if d==1:
        a=min(p[0] for p in pts); b=max(p[0] for p in pts); return max(b-a-1,0)
    F,verts=facets(list(set(pts)))
    _,ip=lattice_points(verts,F)
    return len(ip)

def diff_body(verts):
    D=list(set(tuple(a-b for a,b in zip(v,w)) for v in verts for w in verts))
    F,_=facets(D)
    return F   # list of (n,b): n.x+b>=0

def chord(Fd,u):
    """max t with t u in P-P, exact Fraction"""
    best=None
    for n,b in Fd:
        s=sum(a*c for a,c in zip(n,u))
        if s<0:
            t=Fr(b,-s)
            if best is None or t<best: best=t
    return best

def primitive_dirs(Fd,d,R):
    out=[]
    for u in itertools.product(range(-R,R+1),repeat=d):
        if all(x==0 for x in u) or math.gcd(*u)!=1: continue
        # canonical sign
        f=next(x for x in u if x!=0)
        if f<0: continue
        out.append(u)
    return out

def analyze(verts):
    d=len(verts[0])
    F,verts=facets(verts)
    _,ip=lattice_points(verts,F)
    k=len(ip)
    Delta=set()
    for a,b in itertools.combinations(ip,2):
        u=[x-y for x,y in zip(b,a)]; g=math.gcd(*u); u=[x//g for x in u]
        f=next(x for x in u if x!=0)
        if f<0: u=[-x for x in u]
        Delta.add(tuple(u))
    Fd=diff_body(verts)
    R=max(abs(x) for v in verts for x in v)*2+1
    res=[]
    for u in primitive_dirs(Fd,d,R):
        w=chord(Fd,u)
        if w is None or w<1: continue
        kp=num_interior(project(verts,u))
        res.append((u,w,kp,u in Delta))
    return k,Delta,res
