"""Direct numerical check of every displayed inequality of section 2, of section 4, and the Hardy family for Theorem B (floating point)."""
import numpy as np
rng=np.random.default_rng(3); eps=.25
mx=dict(id=0,L2=0,L3=0,int9=0,five=0,six=0,final=0); nontriv=0; nc=0
for trial in range(1500):
    N=int(rng.integers(2,8)); q=rng.choice([.5,.8,.95]); mu=np.array([1-q,q])
    paths=[()]
    for k in range(N): paths=[p+(i,) for p in paths for i in range(1 if len(paths)>=5 else rng.choice([1,1,2]))]
    L=len(paths); alive=np.ones(1,bool)
    for k in range(N): alive=np.repeat(alive,2)&(rng.random(2*len(alive))<rng.choice([.6,.9,1.]))
    if not alive.any(): continue
    D=[None]*N+[alive]
    for k in range(N-1,-1,-1): D[k]=D[k+1].reshape(-1,2).any(1)
    w=[np.ones(1)]
    for k in range(N): w.append(np.outer(w[-1],mu).ravel())
    p=np.array([(w[k]*D[k]).sum() for k in range(N+1)])
    h=(1+rng.choice([.02,.3,1.])*rng.random((L,2**N)))*alive*rng.choice([.003,.05,1],(L,1))
    hk=[None]*N+[h]                                  # density of leaf w on first k labels
    for k in range(N-1,-1,-1): hk[k]=(hk[k+1].reshape(L,-1,2)*mu).sum(2)
    vert=[{} for _ in range(N+1)]                     # vertex -> leaf indices
    for i,a in enumerate(paths):
        for k in range(N+1): vert[k].setdefault(a[:k],[]).append(i)
    HV=[{v:hk[k][ix].sum(0) for v,ix in vert[k].items()} for k in range(N+1)]
    HM=[{c:hk[k][ix].sum(0) for c,ix in vert[k+1].items()} for k in range(N)]
    tot=HV[0][()][0]
    # rows: (leaf,y) with Q weight
    rows=[(i,y) for i in range(L) for y in range(2**N) if h[i,y]>0]
    I=np.array([r[0] for r in rows]);Yy=np.array([r[1] for r in rows]); Q=h[I,Yy]*w[N][Yy]/tot
    H=np.array([[HV[k][paths[i][:k]][y>>(N-k)] for k in range(N+1)] for i,y in rows])
    Hm=np.array([[HM[k][paths[i][:k+1]][y>>(N-k)] for k in range(N)] for i,y in rows])
    d=H[:,:N]-Hm
    a=np.zeros_like(d)
    for k in range(N):
        s2={c:(HV[k+1][c].reshape(-1,2)**2*mu).sum(1) for c in vert[k+1]}
        a[:,k]=[s2[paths[i][:k+1]][y>>(N-k)]/Hm[r,k]-Hm[r,k] for r,(i,y) in enumerate(rows)]
    W=np.array([[next((t for t in range(N) if x[t]!=z[t]),N) for z in paths] for x in paths])
    J=sum((hk[W[i,j]][i]*hk[W[i,j]][j]*w[W[i,j]]).sum() for i in range(L) for j in range(L))
    m=h@w[N]; E=(np.outer(m,m)/p[W]).sum(); da=d+a
    mx['id']=max(mx['id'],abs(tot*Q@(d.sum(1)+H[:,N])/J-1),abs(tot*(tot+Q@a.sum(1))/J-1))
    qkj={}; atom={}
    for k in range(N+1):
        key=[(paths[i][:k],y>>(N-k)) for i,y in rows]; u={t:n for n,t in enumerate(dict.fromkeys(key))}; g=np.array([u[t] for t in key])
        den=np.bincount(g,Q); ce=lambda x:np.bincount(g,Q*x)/den
        yv=np.array([t[1] for t in u]); 
        vs={}
        for t,n in u.items(): vs.setdefault(t[0],[]).append(n)
        nn=np.zeros(len(u),int); S=np.zeros(len(da)); lhs0=ce(H[:,k])
        qs={}
        for j in range(k,N+1):
            B=np.concatenate([H[:,k:j+1],Hm[:,k:j]],1); G=((B>=(1-eps)*H[:,[k]]*(1-1e-12))&(B<=(1+eps)*H[:,[k]]*(1+1e-12))).all(1)
            qq=ce(G*1.); qs[j]=qq
            for v,ns in vs.items():
                mx['L2']=max(mx['L2'],(qq[ns]*w[k][yv[ns]]).sum()/((1+eps)*p[j]))
            if j>k:
                S=S+da[:,j-1]; c=ce(S); num=lhs0*(1-qq); ok=num>1e-12
                if ok.any(): mx['L3']=max(mx['L3'],(num[ok]/c[ok]).max())
        jm=[]
        while True:
            t=[j for j in range(k,N+1) if p[j]<=2.**(-len(jm))*p[k]*(1+1e-12)]
            if not t: break
            jm.append(t[0])
        for mm,j in enumerate(jm): nn[qs[j]>=.5]=mm
        for v,ns in vs.items(): mx['int9']=max(mx['int9'],(2**(nn[ns]/2)*w[k][yv[ns]]).sum()/(9*p[k]))
        rhs=np.zeros(len(u))
        for n in range(len(u)):
            js=jm[nn[n]+1] if nn[n]+1<len(jm) else N; sel=g==n
            x=da[sel,k:js].sum(1)+(H[sel,N] if nn[n]+1>=len(jm) else 0); rhs[n]=800*(Q[sel]*x).sum()/den[n]
        mx['six']=max(mx['six'],(lhs0/rhs).max()); atom[k]=(nn[g]); nontriv+=int((nn>0).sum())
    R5=tot**2+9*tot*sum((1-p[k]/p[k-1])*(Q@(2.**(-atom[k]/2)*H[:,k])) for k in range(1,N+1))
    mx['five']=max(mx['five'],E/R5); mx['final']=max(mx['final'],E/(41000*J)); nc+=1
print(nc,"instances; atoms with n(v,y)>0:",nontriv)
print("max LHS/RHS (must be <=1; 'id' = identity error; 'L3' = observed constant, claimed <=400):",{k:float("%.4g"%v) for k,v in mx.items()})
# Hardy family: one spine, type m (prob pi_m) survives exactly to level m and leaves the spine there in infinitely many branches.
print("Hardy family: M types, geometric ratio th, sup E/J = top eigenvalue")
for M,th in ((5,.5),(20,.5),(20,.8),(60,.8),(100,.9),(400,.95),(1500,.98)):
    pi=th**np.arange(M); pi/=pi.sum(); p=pi[::-1].cumsum()[::-1]; Dl=np.diff(1/p,prepend=0)
    A=np.sqrt(Dl)[:,None]*np.triu(np.ones((M,M)))*np.sqrt(pi)[None,:]; print("  M=%d th=%.2f  %.4f"%(M,th,np.linalg.norm(A,2)**2))
# Section 4: if sigma(D)<=C cap(D) for all clopen D then E(sigma)<=16C|sigma|.  Exact sup over D of sigma(D)/cap(D) on small trees.
worst=0
for t in range(400):
    N=int(rng.integers(2,7)); paths=[()]
    for k in range(N): paths=[p+(i,) for p in paths for i in range(1 if len(paths)>=7 else rng.choice([1,2,3]))]
    paths=paths[:9]; L=len(paths); W=np.array([[next((u for u in range(N) if x[u]!=z[u]),N) for z in paths] for x in paths])
    f=np.cumprod(np.r_[1,rng.choice([1,1.3,2,6],N)]); K=f[W]; s=rng.exponential(1,L)**3
    def cap(ix):
        def c(pre,k):
            if k==N: return np.inf
            ch={paths[i][:k+1] for i in ix if paths[i][:k]==pre}; tot=0
            for x in ch:
                cc=c(x,k+1); r=f[k+1]-f[k]+(0 if cc==np.inf else 1/cc); 
                if r==0: return np.inf
                tot+=1/r
            return tot
        cc=c((),0); return 1/(1+(0 if cc==np.inf else 1/cc))
    C=max(s[ix].sum()/cap(ix) for b in range(1,2**L) for ix in [[i for i in range(L) if b>>i&1]])
    worst=max(worst,s@K@s/(C*s.sum()))
print("section 4: max E(sigma)/(C sigma) = %.4f (claimed <= 16)"%worst)
