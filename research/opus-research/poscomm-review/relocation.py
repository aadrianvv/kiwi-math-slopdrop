# cost of the obvious bounded-in-l^p device: put z_x in another copy, A(x,z_x)=1, B(z_x,y)=1, for one edge x->y of EVERY copy.
# Graph: 7-cycle oriented by a 3-colouring. Norm of the write-up with s groups, m copies per group, L random transversals.
import numpy as np, sys; from scipy.optimize import linprog; from cost import cyc
C0=cyc(7).astype(int); q=7; Pk=[np.eye(q,dtype=int),C0,C0@C0]; assert not (C0@C0@C0).any()
def gens(s,m,L,rng):
    G=[]
    for l in range(L):
        S=[(j,int(rng.integers(m)),int(rng.integers(q))) for j in range(s)]
        for k in range(3):
            d={}
            for (j,i,v) in S:
                for y in np.nonzero(Pk[k][v])[0]: d[(j,i,int(y))]=1
            if d: G.append(d)
    return G
def gauge(phi,G):   # dual norm: max <phi,u>, <g,u><=1, u<=1 (one-point sets)
    ks=list(phi); loc={x:i for i,x in enumerate(ks)}; rows={tuple(sorted(loc[x] for x in g if x in loc)) for g in G}; rows=[r for r in rows if len(r)>1]
    if not ks: return 0
    M=np.zeros((len(rows),len(ks)))
    for i,r in enumerate(rows): M[i,list(r)]=1
    # one-point sets with k=1,2 as well
    ext=[]
    for (j,i,v) in {(x[0],x[1],w) for x in ks for w in range(q)}:
        for k in (1,2):
            r=[loc[(j,i,int(y))] for y in np.nonzero(Pk[k][v])[0] if (j,i,int(y)) in loc]
            if len(r)>1: e=np.zeros(len(ks)); e[r]=1; ext.append(e)
    M=np.vstack([M]+ext) if len(rows) or ext else np.zeros((1,len(ks)))
    return -linprog(-np.array([phi[x] for x in ks],float),A_ub=M,b_ub=np.ones(len(M)),bounds=(0,1),method='highs').fun
rng=np.random.default_rng(0); x0,y0=[(a,b) for a in range(q) for b in range(q) if C0[a,b]][0]
print("  s   m    L   device          ||A||>=  ||B||>=   product")
for s,m,L in [(4,30,60),(8,30,60),(16,30,60),(32,30,60),(64,60,60),(128,120,60)]:
    G=gens(s,m,L,rng); T=[g for g in G]
    for nm in ("next copy","next group","random copy"):
        if nm=="random copy": pi={}; allc=[(j,i) for j in range(s) for i in range(m)]; pr=rng.permutation(len(allc)); pi={allc[a]:allc[pr[a]] for a in range(len(allc))}
        elif nm=="next copy": pi={(j,i):(j,(i+1)%m) for j in range(s) for i in range(m)}
        else: pi={(j,i):((j+1)%s,i) for j in range(s) for i in range(m)}
        inv={v:k for k,v in pi.items()}
        # A e_{(pi c,y0)} = e_{(c,x0)};  B e_{(c,y0)} = e_{(pi c,y0)}
        a=max(gauge({pi[(j,i)]+(y0,):1 for (j,i,v) in g if v==x0},G) for g in T[:90])
        b=max(gauge({inv[(j,i)]+(y0,):1 for (j,i,v) in g if v==y0},G) for g in T[:90])
        print("%3d %3d %4d   %-12s %8.2f %8.2f %9.2f"%(s,m,L,nm,a,b,a*b),flush=True)
