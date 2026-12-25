"""Adversarial search for large E(nu)/J(nu) (Theorem B) and P/cap_f (Theorem 1).  Floating point, exploratory.
Part 1  arbitrary B subset of {0,1}^N, random asymmetric trees, h >= 0 optimised by multiplicative updates h <- h*(E'h)/(lambda J'h).
Part 2  'type' targets: the label of a trunk edge picks type m with prob pi_m; afterwards type m survives to level k with prob
        s_m(k) (independent of the past).  Then J = sum_m pi_m x_m' K[1/s_m] x_m, E = X' K[1/p] X, X=sum pi_m x_m, p=sum pi_m s_m, exactly,
        so depth and tiny p_N cost nothing.  Leaves may sit at any level l<=N: this is the limit of infinitely many branches below level l.
        Hill climbing over tree, profiles, pi.
Part 3  the same targets: maximise P/cap over finite asymmetric trees (vertex multiplicities real >=1), P by the percolation recursion."""
import numpy as np, sys, time
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def rand_tree(N,maxleaf):
    paths=[()]
    while True:
        paths=[()]
        for k in range(N):
            new=[]
            for p in paths:
                b=1 if len(paths)+len(new)>=maxleaf else rng.choice([1,1,2,3])
                new+=[p+(i,) for i in range(b)]
            paths=new
        if len(paths)<=maxleaf*1.5: break
    L=len(paths); W=np.array([[next((i for i in range(N) if a[i]!=b[i]),N) for b in paths] for a in paths]); return W
def optimise(applyJ,applyE,x,it):
    best=0
    for _ in range(it):
        j=applyJ(x); e=applyE(x); J=(x*j).sum(); Ee=(x*e).sum(); r=Ee/J
        if r>best: best=r; bx=x
        x=x*(e/(r*np.maximum(j,1e-300)))**.7
        x=x/x.max()
    return best,bx
def part1(tm):
    t=time.time(); best=(0,)
    n=0
    while time.time()-t<tm:
        n+=1; N=int(rng.integers(3,8)); W=rand_tree(N,int(rng.integers(3,10))); q=rng.choice([.5,.7,.9,.97])
        # B from a random survival tree with strongly varying rates
        alive=np.ones(1,bool)
        for k in range(N):
            keep=rng.random(2*len(alive))<rng.choice([.4,.7,1.]); alive=np.repeat(alive,2)&keep
        if not alive.any(): continue
        D=[None]*(N+1); D[N]=alive
        for k in range(N-1,-1,-1): D[k]=D[k+1].reshape(-1,2).any(1)
        w=[np.ones(1)]
        for k in range(N): w.append((w[-1][:,None]*np.array([1-q,q])).reshape(-1))
        p=np.array([(w[k]*D[k]).sum() for k in range(N+1)])
        L=len(W); Kp=1/p[W]
        S=[(W==k).astype(float) for k in range(N+1)]
        def aJ(h):          # gradient/2 w.r.t. h in L2(mu^N)
            g=np.zeros_like(h); cur=h
            for k in range(N,-1,-1):
                g+=np.repeat(S[k]@cur,2**(N-k),1)
                if k: cur=(cur.reshape(L,-1,2)*np.array([1-q,q])).sum(2)
            return g*wN
        wN=w[N]
        def aE(h): return (Kp@(h@wN))[:,None]*wN
        h0=rng.random((L,2**N))*D[N]*rng.choice([.05,1],(L,1))
        # quadratic form with weights: J=sum h * aJ(h)
        r,_=optimise(aJ,aE,h0,120)
        if r>best[0]: best=(r,N,L,q)
    print("part 1: %d random (tree,B), optimised measures: max E/J = %.4f at N=%d, leaves=%d, q=%.2f"%((n,)+best)); sys.stdout.flush()
def gen_tree(n,N):     # sequential: leaf i branches off leaf par[i] at level at[i]; ends at lev[i]
    par=[0]+[int(rng.integers(0,i)) for i in range(1,n)]; at=[0]+[int(rng.integers(1,N+1)) for i in range(1,n)]; lev=[int(rng.integers(1,N+1)) for i in range(n)]
    return [par,at,lev]
def wedge(T):
    par,at,lev=T; n=len(lev); W=np.zeros((n,n),int); W[0,0]=lev[0]; full=[99]*n
    for i in range(1,n):
        for j in range(i):
            W[i,j]=W[j,i]=min(at[i],99 if j==par[i] else W[par[i],j])
        W[i,i]=lev[i]
    m=np.minimum.outer(np.array(lev),np.array(lev)); return np.maximum(np.minimum(W,m),1)
def ratio(T,s,pi,x,it):
    W=wedge(T); Ks=1/s[:,W]; p=pi@s; Kp=1/p[W]
    aJ=lambda x: pi[:,None]*np.einsum('mij,mj->mi',Ks,x)
    aE=lambda x: pi[:,None]*(Kp@(pi@x))[None,:]
    return optimise(aJ,aE,x,it)
def part2(tm,M,N,n):
    t=time.time(); glob=(0,)
    while time.time()-t<tm:
        T=gen_tree(n,N); inc=rng.exponential(1,(M,N+1))*rng.choice([0,1,4],(M,N+1)); inc[:,:2]=0
        lp=-np.arange(M)*rng.uniform(.3,3)
        def st(inc,lp): return np.exp(-np.cumsum(inc,1)),np.exp(lp-lp.max())/np.exp(lp-lp.max()).sum()
        s,pi=st(inc,lp); r,x=ratio(T,s,pi,rng.random((M,n)),60)
        stale=0
        while stale<250 and time.time()-t<tm:
            T2=[list(a) for a in T]; i2=inc.copy(); l2=lp.copy(); u=rng.random()
            if u<.4:
                i=int(rng.integers(0,n)); c=int(rng.integers(0,3))
                if c==0 and i: T2[0][i]=int(rng.integers(0,i))
                elif c==1 and i: T2[1][i]=int(rng.integers(1,N+1))
                else: T2[2][i]=int(rng.integers(1,N+1))
            elif u<.85:
                a,b=int(rng.integers(0,M)),int(rng.integers(2,N+1)); i2[a,b]=rng.choice([0,i2[a,b]*rng.uniform(.5,2),rng.exponential(3)])
            else: l2[int(rng.integers(0,M))]+=rng.normal()
            s,pi=st(i2,l2); r2,x2=ratio(T2,s,pi,np.maximum(x,1e-3)*rng.uniform(.8,1.2,x.shape),40)
            if r2>r*(1+1e-6): stale=0 if r2>r*1.0005 else stale+1; T,inc,lp,r,x=T2,i2,l2,r2,x2
            else: stale+=1
        if r>glob[0]: glob=(r,T,inc,lp,x)
    r,T,inc,lp,x=glob; print("part 2: M=%d types, N=%d levels, %d leaves: max E/J = %.4f"%(M,N,n,r)); sys.stdout.flush(); return glob
# part 3: explicit tree: nodes with parent, level, log-multiplicity
def PoverCap(tree,s,pi):
    par,lev,mult=tree; n=len(par); p=pi@s; f=1/p
    def rec(g,phi):          # generic post-order
        pass
    ch=[[] for _ in range(n)]
    for i in range(1,n): ch[par[i]].append(i)
    P=0
    for m in range(len(pi)):
        a=np.ones(n)
        for i in range(n-1,-1,-1):
            if ch[i]: a[i]=-np.expm1(sum(mult[c]*np.log1p(-min(a[c]*s[m,lev[c]]/s[m,lev[i]],1-1e-15)) for c in ch[i]))
        P+=pi[m]*a[0]
    C=np.full(n,np.inf)
    for i in range(n-1,-1,-1):
        if ch[i]:
            c=0
            for j in ch[i]:
                R=f[lev[j]]-f[lev[i]]+(0 if C[j]==np.inf else 1/C[j]); c=np.inf if R<=0 else c+mult[j]/R
            C[i]=c
    cap=1/(1+(0 if C[0]==np.inf else 1/C[0])); return P/cap
def part3(tm,M,N):
    t=time.time(); glob=0
    while time.time()-t<tm:
        def newtree():
            par,lev=[0],[1]; fr=[0]
            for k in range(2,N+1):
                nf=[]
                for v in fr:
                    for _ in range(1+(rng.random()<.35 and len(fr)<6)): par.append(v);lev.append(k);nf.append(len(par)-1)
                fr=nf
            return par,lev,np.exp(rng.exponential(.7,len(par)))
        tr=newtree(); inc=rng.exponential(1,(M,N+1)); inc[:,:2]=0; lp=-np.arange(M)*rng.uniform(.3,3)
        st=lambda inc,lp:(np.exp(-np.cumsum(inc,1)),np.exp(lp)/np.exp(lp).sum())
        r=PoverCap(tr,*st(inc,lp)); stale=0
        while stale<400 and time.time()-t<tm:
            mu=tr[2].copy(); i2=inc.copy(); l2=lp.copy(); u=rng.random()
            if u<.45: j=int(rng.integers(0,len(mu))); mu[j]=max(1,mu[j]*np.exp(rng.normal()*1.))
            elif u<.85: a,b=int(rng.integers(0,M)),int(rng.integers(2,N+1)); i2[a,b]=rng.choice([0,i2[a,b]*rng.uniform(.5,2),rng.exponential(1.5)])
            else: l2[int(rng.integers(0,M))]+=rng.normal()
            r2=PoverCap((tr[0],tr[1],mu),*st(i2,l2))
            if r2>r: stale=0 if r2>r*1.0003 else stale+1; tr=(tr[0],tr[1],mu);inc,lp,r=i2,l2,r2
            else: stale+=1
        glob=max(glob,r)
    print("part 3: M=%d types, N=%d levels: max P/cap = %.4f"%(M,N,glob)); sys.stdout.flush()
if __name__=="__main__":
    part1(40)
    for M,N,n in ((2,4,4),(2,8,8),(4,8,8),(4,14,12),(8,14,14)): part2(35,M,N,n)
    for M,N in ((1,6),(2,6),(4,6),(1,12),(4,12)): part3(30,M,N)
