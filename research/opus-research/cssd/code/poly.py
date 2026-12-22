import numpy as np, itertools, math
from fractions import Fraction as Fr
from scipy.spatial import ConvexHull
import sympy

def facets(pts):
    """pts: integer points (list of tuples) spanning R^d. Returns list of (u, b) integer with u.x + b >= 0 on P, primitive, and vertices."""
    P=np.array(pts,dtype=float); d=P.shape[1]
    if d==1:
        lo=min(p[0] for p in pts); hi=max(p[0] for p in pts)
        return [((1,),-lo),((-1,),hi)], [(lo,),(hi,)]
    H=ConvexHull(P)
    res=set()
    for simp in H.simplices:
        S=[pts[i] for i in simp]
        M=sympy.Matrix([[S[j][i]-S[0][i] for i in range(d)] for j in range(1,d)])
        ns=M.nullspace()
        assert len(ns)==1
        n=ns[0]; den=sympy.ilcm(*[x.q for x in n]); n=[int(x*den) for x in n]
        g=math.gcd(*n); n=[x//g for x in n]
        b=-sum(a*c for a,c in zip(n,S[0]))
        vals=[sum(a*c for a,c in zip(n,p))+b for p in pts]
        if min(vals)<0: n=[-x for x in n]; b=-b
        res.add((tuple(n),b))
    verts=[pts[i] for i in H.vertices]
    return sorted(res), verts

def lattice_points(pts,F):
    d=len(pts[0]); lo=[min(p[i] for p in pts) for i in range(d)]; hi=[max(p[i] for p in pts) for i in range(d)]
    grid=np.array(list(itertools.product(*[range(lo[i],hi[i]+1) for i in range(d)])),dtype=np.int64)
    U=np.array([f[0] for f in F],dtype=np.int64); B=np.array([f[1] for f in F],dtype=np.int64)
    vals=grid@U.T+B
    inside=(vals>=0).all(axis=1); interior=(vals>0).all(axis=1)
    return [tuple(x) for x in grid[inside]], [tuple(x) for x in grid[interior]]

def mu_poly(pts, F=None, return_x=False):
    if F is None: F,_=facets(pts)
    d=len(pts[0])
    allp,intp=lattice_points(pts,F)
    assert intp, "hollow"
    p=np.array(intp[0])
    U=np.array([f[0] for f in F],dtype=np.int64); B=np.array([f[1] for f in F],dtype=np.int64)
    beta=U@p+B  # >0
    Lb=int(np.lcm.reduce(beta))
    w=Lb//beta   # gamma(y)= max_F -u.y*w_F / Lb
    # candidate x's (relative to origin at p): vertices of arrangement in (y,t), L_F(y,t)=u.y+beta t in Z
    cands=set()
    Mfull=np.hstack([U,beta[:,None]])
    for sub in itertools.combinations(range(len(F)),d+1):
        M=sympy.Matrix(Mfull[list(sub)].tolist())
        det=M.det()
        if det==0: continue
        Minv=M.inv()
        D=int(abs(det))
        gens=[tuple(int((Minv[r,c]*D)%D) for r in range(d)) for c in range(d+1)]  # x part numerators mod D
        G={tuple([0]*d)}; fr=list(G)
        while fr:
            nf=[]
            for g in fr:
                for h in gens:
                    e=tuple((a+b)%D for a,b in zip(g,h))
                    if e not in G: G.add(e); nf.append(e)
            fr=nf
        for g in G:
            # reduce fraction
            gg=math.gcd(D,*g)
            cands.add((tuple(a//gg for a in g),D//gg))
    # evaluate phi exactly at each candidate
    R=int(math.ceil(d/2*max(np.abs(np.array(pts)-p).max(),1)))+1
    Z=np.array(list(itertools.product(range(-R,R+1),repeat=d)),dtype=np.int64)
    best=Fr(-1); bx=None
    for (num,D) in cands:
        Y=np.array(num,dtype=np.int64)[None,:]-D*Z   # D*(x-z)
        vals=(-(Y@U.T))*w[None,:]   # gamma*(Lb*D)
        g=vals.max(axis=1).min()
        v=Fr(int(g),Lb*D)
        if v>best: best=v; bx=(num,D)
    if return_x: return best,bx,len(intp)
    return best

if __name__=="__main__":
    print(mu_poly([(-1,-1),(1,0),(0,1)]), mu_poly([(-1,0),(1,0),(0,0),(0,4)]))
    print(mu_poly([(1,0,0),(0,1,0),(-1,-1,0),(0,0,4)]))
    print(mu_poly([(0,0),(3,0),(0,3),(3,3)]))
