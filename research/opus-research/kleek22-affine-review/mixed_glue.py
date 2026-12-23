#!/usr/bin/env python3
"""Exact test of Prop. 12 with charts of the TWO sizes N=k(n+1) and N-1 together (the (†) case s=0, k>=2), n=2 or 3.
All arithmetic over Q (python-flint); floats only propose rational points near cos, sin.
usage: mixed_glue.py n k per seed [etafactor]
Targets: `per` n-polytopes for every facet number N' from n+1 to N; N'=N uses size-N charts (types I, II_m, every m forced
at least once), N'<N is filled up to N-1 points by repetition and uses size-(N-1) charts of type I.
P = conv of the full blocks Psi_s(P_s^0) (all vertices enumerated).  Checked: every vertex of every block satisfies every
inequality of every chart; every vertex of every target lies in its block; phi(0) interior; dim P = d.
etafactor (default 1) enlarges the images g_s(F_s^0) and is a negative control."""
import sys, random, itertools, math
from collections import Counter
from flint import fmpq as Q, fmpq_mat
n,k,per,seed=map(int,sys.argv[1:5]); ETA=Q(int(sys.argv[5])) if len(sys.argv)>5 else Q(1); assert n in(2,3) and k>=2
rng=random.Random(seed); n1=n+1; NN=k*n1; d=k*n; D=2*(n-1)
sgn=lambda x:(x>0)-(x<0)
def mat(rows): return fmpq_mat(len(rows),len(rows[0]),[x for r in rows for x in r])
def lst(M): return [[M[i,j] for j in range(M.ncols())] for i in range(M.nrows())]
def dot(a,b): 
    s=Q(0)
    for x,y in zip(a,b): s+=x*y
    return s
def solve(cols,v):
    A=mat(cols).transpose()
    if A.det()==0: return None
    return [r[0] for r in lst(A.solve(mat([[x] for x in v])))]
def kernel(rows,ncol):
    if not rows: return [[Q(int(i==j)) for i in range(ncol)] for j in range(ncol)]
    R,rk=mat(rows).rref(); piv=[]
    for i in range(rk): piv.append(next(j for j in range(ncol) if R[i,j]!=0))
    out=[]
    for f in range(ncol):
        if f in piv: continue
        x=[Q(0)]*ncol; x[f]=Q(1)
        for i,p in enumerate(piv): x[p]=-R[i,f]
        out.append(x)
    return out
def rank(rows): return mat(rows).rref()[1]
def rat(x,q=10**6): return Q(round(x*q),q)
def sqrtup(x):                                   # rational >= sqrt(x), tight
    q=10**12; r=math.isqrt(int(x.p)*q*q//int(x.q)+1)+1
    return Q(r,q)
norm=lambda v:sqrtup(dot(v,v))
def sph(a):
    q=sum(x*x for x in a); return [2*x/(q+1) for x in a]+[(q-1)/(q+1)]
def dist2(a,b): return dot([x-y for x,y in zip(a,b)],[x-y for x,y in zip(a,b)])
def zero_inside(U):                              # exact: 0 in int conv U, via the bounded vertex enumeration of Q_U
    return verts(U) is not None
def verts(U):                                    # vertices of Q_U; None if unbounded
    U=[u for i,u in enumerate(U) if u not in U[:i]]
    V=[]
    for I in itertools.combinations(U,n):
        A=mat(I)
        if A.det()==0: continue
        w=[r[0] for r in lst(A.solve(mat([[Q(1)]]*n)))]
        if all(dot(u,w)<=1 for u in U) and w not in V: V.append(w)
    # Q_U bounded iff no nonzero w with u.w<=0 for all u: test on the finitely many candidate rays
    if rank(U)<n: return None
    for I in itertools.combinations(U,n-1):
        for r in kernel(I,n):
            for sg in (1,-1):
                if all(sg*dot(u,r)<=0 for u in U): return None
    return V
def polytope(Np,special=None):
    """Np distinct rational points on the unit sphere with 0 in the interior; special=m: 0 in relint conv of m of them"""
    while True:
        if special==2: a=[rat(rng.uniform(-1.5,1.5),20) for _ in range(n-1)]; u=sph(a); U=[u,[-x for x in u]]
        elif special==3:                         # three points on the equator x_3=0
            U=[]
            for t in (0,2.1,4.2):
                s=rat(math.tan((t+rng.uniform(-.3,.3))/2),20); U.append([(1-s*s)/(1+s*s),2*s/(1+s*s),Q(0)])
            if any(x<=0 for x in (solve([[Q(1)]+u[:2] for u in U],[Q(1),Q(0),Q(0)]) or [Q(-1)])): continue
        else: U=[]
        while len(U)<Np:
            u=sph([rat(rng.uniform(-2,2),20) for _ in range(n-1)])
            if min([dist2(u,w) for w in U]+[Q(4)])>Q(1,6*Np): U.append(u)
        if rank([[Q(1)]+u for u in U])<n1: continue
        V=verts(U)
        if V and max(dot(v,v) for v in V)<=60: return U,V
e=[Q(1)]+[Q(0)]*n
def fullchart(U,special=None,shuffle=False):
    """Sections 4,5 over Q (every nonzero number a unit). returns (type, rows, h, lam)"""
    N=len(U); H=[[Q(1)]+u for u in U]; kk,s=divmod(N,n1); sp=set(range(special or 0))
    if shuffle:                                   # permute the facets (in place), so that M_+ varies
        pm=list(range(N)); rng.shuffle(pm); U[:]=[U[i] for i in pm]; H=[H[i] for i in pm]; sp={pm.index(i) for i in sp}
    for att in range(4000):
        R=list(range(N)); rng.shuffle(R); B=R[:n1]
        if special and att<3500 and not sp<=set(B): continue
        if rank([H[b] for b in B])<n1: continue
        rest=R[n1:]; bl=[]; ok=True
        for j in range(kk-1 if s else 0):            # Lemma 5: the removal step, works for repeated points
            X=rest[:n1+1]; x=rng.choice(kernel(lst(mat([H[i] for i in X]).transpose()),n1+1)); p=max(range(n1+1),key=lambda i:abs(x[i]))
            C=[i for i in X if i!=X[p]]; bl.append((C,X[p],[-x[i]/x[p] for i in range(n1+1) if i!=p])); rest=[i for i in rest if i not in C]
        for j in range(0 if s else kk-1):
            C=rest[j*n1:(j+1)*n1]
            if rank([H[y] for y in C])<n1: ok=False; break
            later=rest[(j+1)*n1:]+B
            w=rng.choice(later); be=solve([H[y] for y in C],H[w]); bl.append((C,w,be))
        if not ok: continue
        S=rest if s else []; HB=[H[b] for b in B]; h=[Q(0)]*N; lam=[None]*N; typ=1
        def fromal(al):
            for b,a in zip(B,al): h[b]=Q(sgn(a)); lam[b]=abs(a) if a!=0 else Q(1)
        def weights():
            for C,w,be in reversed(bl):
                for y,a in zip(C,be): lam[y]=abs(a)*lam[w] if a!=0 else Q(1)
        al=solve(HB,e)
        if s:
            v=S[0]; fromal(solve(HB,[x+y for x,y in zip(e,H[v])])); h[v]=Q(-1)
            for i in S: lam[i]=Q(1)
            weights()
        else:
            c3=[j for j,(C,w,be) in enumerate(bl) if w in B and al[B.index(w)]>0]
            if min(al)<0:
                if special: continue
                fromal(al); weights()
            elif c3:
                if special: continue
                C,w,be=bl[c3[0]]; ib=B.index(w); y0=max(range(n1),key=lambda i:be[i]); ka=solve(HB,H[C[y0]]); DD=Q(1)
                while abs(DD*be[y0]*ka[ib])>Q(1,2): DD/=2
                ab=al[ib]/(1-DD*be[y0]*ka[ib]); fromal([ab if i==ib else al[i]+DD*be[y0]*ab*ka[i] for i in range(n1)]); h[C[y0]]=-DD; weights()
            else:
                fromal(al); weights(); typ=sum(a>0 for a in al); assert 2<=typ<=n
                if special and typ!=special: continue
        if special and typ==1: continue
        rows=[]
        for C,w,be in bl:
            r=[Q(0)]*N
            for y,a in zip(C,be): r[y]=Q(-sgn(a))
            r[w]=Q(1); rows.append(r)
        # (2.2)
        ev=lambda r:[sum((r[i]*lam[i]*H[i][l] for i in range(N)),Q(0)) for l in range(n1)]
        assert min(lam)>0 and all(ev(r)==[0]*n1 for r in rows) and ev(h)==e and rank(rows+[h])==kk
        return typ,rows,h,lam
    raise RuntimeError("no chart of the wanted type found")
# ---- targets and charts
T=[]
for m in [None]+list(range(2,n+1)):
    for _ in range(per):
        U,V=polytope(NN,m); T.append((NN,U,V,fullchart(U,m,True)))
for Np in range(NN-1,n,-1):
    for _ in range(per):
        U,V=polytope(Np); U=U+[rng.choice(U) for _ in range(NN-1-Np)]; perm=list(range(NN-1)); rng.shuffle(perm); U=[U[i] for i in perm]
        T.append((Np,U,V,fullchart(U)))
charts=[]; cid=[]
for Np,U,V,(typ,rows,h,lam) in T:
    key=(len(U),typ,rows,h)
    if key not in charts: charts.append(key)
    cid.append(charts.index(key))
cc=max(max(t[3][3]) for t in T); c1=(n+1)*cc+1; M=len(charts)
print(f"n={n} N={NN} d={d}: {len(T)} targets, facet numbers",dict(Counter(t[0] for t in T)),"; charts (size,type):",dict(Counter((a[0],a[1]) for a in charts)))
# ---- Choice 1: rational Fejer data
pt=lambda t:(lambda s:((1-s*s)/(1+s*s),2*s/(1+s*s)))(rat(math.tan(t/2)))
W={}; f={}                                        # f[m] = list of (const, coefvector)
gam=lambda c,s:[c,s] if n==2 else [c,s,2*c*c-1,2*c*s]
for m in range(2,n+1):
    nd=[pt(m+2*math.pi*i/m) for i in range(1,m+1)]
    if m==2: nd[1]=(-nd[0][0],-nd[0][1])
    W[m]=[gam(*p) for p in nd]
    g=[(Q(1,m),[Q(2,m)*(1-Q(j//2+1,m))*x if j//2+1<m else Q(0) for j,x in enumerate(w)]) for w in W[m]]
    g[-1]=(1-sum((a[0] for a in g[:-1]),Q(0)),[-sum((a[1][j] for a in g[:-1]),Q(0)) for j in range(D)])
    Mx=mat([[a[0]+dot(a[1],w) for w in W[m]] for a in g]).inv()
    f[m]=[(sum((Mx[i,l]*g[l][0] for l in range(m)),Q(0)),[sum((Mx[i,l]*g[l][1][j] for l in range(m)),Q(0)) for j in range(D)]) for i in range(m)]
    assert all(a[0]+dot(a[1],w)==int(i==l) for i,a in enumerate(f[m]) for l,w in enumerate(W[m]))
    assert sum((a[0] for a in f[m]),Q(0))==1 and all(sum((a[1][j] for a in f[m]),Q(0))==0 for j in range(D)) and all(norm(a[1])<=1+Q(1,1000) for a in f[m])
    assert all(dot(w,w)==n-1 for w in W[m])
fm=lambda m,x:[a[0]+dot(a[1],x) for a in f[m]]
# ---- Choices 2-5
base=rng.uniform(0,6); cs=[]
for s in range(M):
    c,sn=pt(base+2*math.pi*s/M); cs.append([Q(0)]*D+[c,sn]+[Q(0)]*(d-D-2))
R=2*sqrtup(Q(n-1))+2
mx=[max(dot(cs[s],cs[t]) for t in range(M) if t!=s) for s in range(M)]
marg=[min(fm(m,p)) for m in W for p in [[Q(0)]*D]+[w for m2 in W if m2!=m for w in W[m2]]]; assert min(marg)>0
eps=min([Q(1,n+1)]+[(1-x)/2 for x in mx]+[x*Q(9,10) for x in marg])
# ---- Choice 6: coordinates z = Z0 + Z1 y  (y in N_m, given in an orthogonal splitting c_s + c_s^perp), x = g(z)
def block_vertices(N,rows,h,free):                # vertices of {z>=0, z<=c1, rho z=0, h z=1}
    kk=N-d; EQ=rows+[h]; out=set()
    for J in itertools.combinations(range(N),kk):
        A=mat([[r[j] for j in J] for r in EQ])
        if A.det()==0: continue
        Ai=A.inv(); I=[i for i in range(N) if i not in J]
        for ch in itertools.product((Q(0),c1),repeat=d):
            rhs=[-dot([r[i] for i in I],ch) for r in EQ]; rhs[-1]+=1
            z=[None]*N; bad=False
            for a,j in enumerate(J):
                x=Q(0)
                for b in range(kk): x+=Ai[a,b]*rhs[b]
                if x<0 or x>c1: bad=True; break
                z[j]=x
            if bad: continue
            for i,x in zip(I,ch): z[i]=x
            out.add(tuple(z))
    return [list(z) for z in out]
maps=[]; BV=[]
for s,(N,typ,rows,h) in enumerate(charts):
    Mp=[i for i in range(N) if typ>1 and h[i]==1]; Fi=[i for i in range(N) if i not in Mp]
    # direction space of X_s in the coordinates Fi
    eq=[[r[i] for i in Fi] for r in rows]+([] if typ>1 else [[h[i] for i in Fi]]); V=kernel(eq,len(Fi)); q=len(V); assert q==d-(typ-1 if typ>1 else 0)
    lam0=T[cid.index(s)][3][3]; p0=[lam0[i] for i in Fi]
    # strictly positive recession direction v (type I: from the chart; found as |h.z^-|lam+z^- , here by LP-free search over generators)
    if typ>1: v=p0[:]
    else:
        v=None
        # extreme rays of the cone {z>=0, rho z=0}: sums with h<0, h>0, h=0
        rays=[]
        kk=len(rows)
        for J in itertools.combinations(range(N),kk+1):
            K=kernel([[r[j] for j in J] for r in rows],kk+1) if rows else [[Q(1)]]
            if len(K)!=1: continue
            r=K[0]
            if max(r)<=0: r=[-x for x in r]
            if min(r)<0: continue
            z=[Q(0)]*N
            for j,x in zip(J,r): z[j]=x
            rays.append(z)
        hz=[dot(h,z) for z in rays]; zm=next(z for z,x in zip(rays,hz) if x<0); a=-dot(h,zm)
        v=[a*x+y for x,y in zip(lam0,zm)]
        assert min(v)>0 and dot(h,v)==0 and all(dot(r,v)==0 for r in rows)
    ln=norm(v); v=[x/ln for x in v]
    bas=[v]
    for w in V:
        if len(bas)<q and rank(bas+[w])==len(bas)+1: bas.append(w)
    assert len(bas)==q
    # N_m = ker l_m + E_0
    if typ>1: kl=[x+[Q(0)]*(d-D) for x in kernel([a[1] for a in f[typ]],D)]
    else: kl=[[Q(int(i==j)) for i in range(d)] for j in range(D)]
    c=cs[s]; perp=[Q(0)]*d; perp[D],perp[D+1]=-c[D+1],c[D]
    tb=[[-x for x in c]]+kl+[perp]+[[Q(int(i==j)) for i in range(d)] for j in range(D+2,d)]; assert len(tb)==q
    # T: bas[i] -> tb[i].  z-coordinate functionals zeta_i on Y: need bound a with B(-c,1/a) in the cone
    G=mat([[dot(x,y) for y in tb] for x in tb]).inv()
    a=Q(1)
    for i in range(len(Fi)):
        co=[b[i] for b in bas]; gn=dot(co,[dot([G[r,t] for t in range(q)],co) for r in range(q)]); a=max(a,norm([sqrtup(gn)])/v[i])
    delta=1-(mx[s]+eps); mu=delta/(a*(R+1))
    z2co=mat([b for b in bas]).transpose()        # Fi-coordinates from coefficients
    piv=[]
    for i in range(len(Fi)):
        if len(piv)<q and rank([[z2co[j,t] for t in range(q)] for j in piv+[i]])==len(piv)+1: piv.append(i)
    Zi=mat([[z2co[j,t] for t in range(q)] for j in piv]).inv()
    def Y(zF,Zi=Zi,piv=piv,p0=p0,q=q,tb=tb):                                    # y=T(z-p0) in R^d, split as (c.y, y_perp)
        dz=[zF[j]-p0[j] for j in piv]; co=[dot([Zi[r,t] for t in range(q)],dz) for r in range(q)]
        return -co[0],[sum((co[r]*tb[r][j] for r in range(1,q)),Q(0)) for j in range(d)]
    bv=block_vertices(N,rows,h,Fi); mxn=Q(0)
    for z in bv:
        cy,yp=Y([z[i] for i in Fi]); w=[mu*cy*x+y for x,y in zip(c,yp)]; mxn=max(mxn,dot(w,w))
    eta=ETA*eps/sqrtup(mxn)
    def Psi(z,Y=Y,c=c,mu=mu,eta=eta,typ=typ,Mp=Mp,Fi=Fi):
        cy,yp=Y([z[i] for i in Fi]); x=[ci+eta*(mu*cy*ci+y) for ci,y in zip(c,yp)]
        if typ>1:
            for i,g in zip(Mp,W[typ]):
                for j in range(D): x[j]+=z[i]*g[j]
        return x
    # inverse, as an exact affine map x -> z, obtained from d+1 affinely independent points of A_C
    K=kernel(rows+[h],N); assert len(K)==d
    pts=[lam0]+[[x+y for x,y in zip(lam0,w)] for w in K]; X=[[Q(1)]+Psi(z) for z in pts]
    Inv=mat(X).inv()*mat(pts)                     # row vector (1,x) * Inv = z   (invertible <=> Psi_s is an isomorphism)
    maps.append((Psi,Inv)); BV.append([Psi(z) for z in bv]); print(f"  chart {s}: size {N} type {'I' if typ==1 else 'II_'+str(typ)}, {len(bv)} block vertices",flush=True)
# ---- Step 2: all vertices of all blocks against all charts
bad=0; tot=0; tight=Counter()
for t in range(M):
    X=mat([[Q(1)]+x for x in BV[t]])
    for s in range(M):
        Z=X*maps[s][1]
        for i in range(Z.nrows()):
            for j in range(Z.ncols()):
                tot+=1
                if Z[i,j]<0: bad+=1
                elif Z[i,j]==0 and s!=t: tight[("same type" if charts[s][1]==charts[t][1] else "other type")]+=1
print(f"Step 2: {tot} exact inequalities, {bad} violated; tight between different charts: {dict(tight)}")
if bad: print("FAIL"); sys.exit(1)
# ---- Step 4: targets
allv=[x for b in BV for x in b]
for (Np,U,V,(typ,rows,h,lam)),s in zip(T,cid):
    N=len(U); phi=lambda w:[lam[i]*(1-dot(U[i],w)) for i in range(N)]
    for w in V:
        z=phi(w); assert all(0<=x<=c1 for x in z) and dot(h,z)==1 and all(dot(r,z)==0 for r in rows)
    z=phi([Q(0)]*n); assert all(0<x<c1 for x in z)
    # exactly Np facets, and each inequality u_i.w<=1 is, pulled back by Phi, a valid inequality of P (that is Step 2 for chart s)
    assert len(set(map(tuple,U)))==Np
    for u in U: assert rank([[Q(1)]+w for w in V if dot(u,w)==1])==n
    for i in range(N):                            # coordinate i of Psi_s^{-1} restricted to Phi(R^n) is lam_i(1-u_i.w)
        for w in [[Q(0)]*n]+[[Q(int(a==b)) for a in range(n)] for b in range(n)]:
            x=[Q(1)]+maps[s][0](phi(w)); assert dot(x,[maps[s][1][r,i] for r in range(d+1)])==lam[i]*(1-dot(U[i],w))
assert rank([[Q(1)]+x for x in allv[:200]]+[[Q(1)]+x for x in rng.sample(allv,min(len(allv),200))])==d+1
print(f"all {len(T)} targets are proper sections of the one {d}-polytope P  OK")
