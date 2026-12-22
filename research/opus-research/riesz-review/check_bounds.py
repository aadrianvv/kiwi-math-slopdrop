"""Independent numerical tests for riesz/PROOF.md (floating point; evidence only).
S = hexagon with generators (sqrt2,0),(0,1),(1,1): d=2, rank 3, alpha=(sqrt2,0), v=q=1
(rotation NOT ergodic on T^2).
A. formula (1) with the explicit G_s of Lemma 2.
B. dual sequences on I: lower synthesis and lower analysis bounds for many z.
C. the frequencies Lambda_omega on S: lower synthesis and lower analysis bounds.
By Lemma 4 the bounds in C must not be worse than the worst ones in B."""
import numpy as np, itertools
rng=np.random.default_rng(7); r2=np.sqrt(2.)
g=np.array([[r2,0],[0,1],[1,1.]])
N=np.stack([-g[:,1],g[:,0]],1); H=.5*np.abs(N@g.T).sum(1)
ins=lambda x:(np.abs(x@N.T)<H).all(-1)
vol=1+2*r2
R=np.array(list(itertools.product(range(-3,4),range(-2,3))),float)
n=lambda y,s: ins(np.stack([y,s],-1)[...,None,:]+R).sum(-1)
# --- A. slices x2=const of S are intervals [l,r]; each end is on a facet, paired with v_i.
# facets (outward normal with u'>0): centre c, k = coefficient of alpha in v=2c
def facets():
    out=[]
    for i in range(3):
        e=g[i]; nu=np.array([e[1],-e[0]]); sg=np.sign(g@nu); sg[i]=0
        c=.5*(sg@g); out.append((c,e,2*c))
        out.append((-c,e,-2*c))
    return out
def Gs(s):
    pts=[];w=[]
    for c,e,v in facets():
        nu=np.array([e[1],-e[0]]); nu=nu if nu@c>0 else -nu
        if abs(nu[0])<1e-12 or nu[0]<0: continue     # one term per pair, u'>0
        # v = l + k alpha
        k=[k for k in range(-4,5) if abs((v[0]-k*r2)-round(v[0]-k*r2))<1e-9][0]
        for h in range(-3,4):
            t=(s+h-c[1])/e[1]
            if abs(t)<.5:
                x=c[0]+t*e[0]
                js=range(k) if k>=0 else range(k,0)
                for j in js: pts.append((x-j*r2)%1); w.append(-1. if k>=0 else 1.)   # -Q_k mu
    pts=np.array(pts);w=np.array(w);b=w.sum()
    m=(w*(1-pts)).sum()-b/2
    return lambda y:(w*(pts<(y%1)[:,None])).sum(1)-b*(y%1)-m
err=0;mx=0
for _ in range(300):
    s=rng.random(); G=Gs(s); y=rng.random(400)
    err=max(err,np.abs(n(y,np.full(400,s))-vol-G(y)+G(y+r2)).max()); mx=max(mx,np.abs(G(y)).max())
print("A. max error in n-|S|=(1-R)G_s: %.1e   sup|G|=%.3f"%(err,mx))
# --- B
def dual(z,J,beta):
    s=[]
    for j in range(-J,J+1):
        w=np.mod(z+j*np.array([r2,0]),1)+R; s+=list(j+w[ins(w)]@beta)
    return np.array(s)
def Bb(beta,J,T):
    a=b=9.
    for _ in range(T):
        s=dual(rng.random(2),J,beta)
        a=min(a,np.linalg.eigvalsh(vol*np.sinc(vol*(s[:,None]-s)))[0])
        kk=np.arange(-int(vol*J*.6),int(vol*J*.6)+1)/vol
        M=np.sinc(vol*(s[:,None]-kk))*np.sqrt(vol)*np.exp(-1j*np.pi*vol*(s[:,None]-kk))
        b=min(b,np.linalg.eigvalsh(M.conj().T@M)[0])
    return a,b
best=max(((min(Bb(np.array(bt),12,6)),bt) for bt in itertools.product(np.linspace(-.24,.24,13),np.linspace(-.24,.24,13)) if np.abs(np.array([[(r2+1)/2,1],[(r2-1)/2+0,0],[(r2+1)/2,0]])@bt).max()<.25),key=lambda t:t[0])
beta=np.array(best[1]); print("beta",beta)
for J,T in ((10,60),(30,60),(90,30),(200,10)):
    print("B. dual, clusters |j|<=%d: synthesis >= %.1e, analysis >= %.1e"%((J,)+Bb(beta,J,T)))
# --- C
def ft(xi):
    q2=(xi**2).sum(-1); sm=q2<1e-16; q2=np.where(sm,1,q2); out=0
    for c,e,v in facets():
        nu=np.array([e[1],-e[0]]); nu=nu if nu@c>0 else -nu
        out=out+(xi@nu)*np.exp(-2j*np.pi*(xi@c))*np.sinc(xi@e)
    return np.where(sm,vol,1j*out/(2*np.pi*q2)).real
def Lam(om,M):
    out=[]
    for m in itertools.product(range(-M,M+1),repeat=2):
        t=(om-r2*m[0])%1
        while t<vol: out.append(np.array(m)-beta*t); t+=1
    return np.array(out)
for M in (3,5,7,10):
    L=Lam(.37,M); a=np.linalg.eigvalsh(ft(L[:,None]-L))[0]
    K=max(1,M//2)            # test functions: exponentials with |xi|_inf <= K, spacing .4
    x=np.arange(-K,K+.01,.4); X=np.array(list(itertools.product(x,x)))
    G=ft(X[:,None]-X); w,U=np.linalg.eigh(G); U=U[:,w>1e-2*w[-1]]/np.sqrt(w[w>1e-2*w[-1]])
    B=ft(L[:,None]-X)@U
    print("C. Lambda section M=%d (%d freq.): synthesis %.1e, analysis on %d test dims %.1e"%(M,len(L),a,U.shape[1],np.linalg.eigvalsh(B.T@B)[0]))
