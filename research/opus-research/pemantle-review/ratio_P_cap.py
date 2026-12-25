"""P(Gamma;B)/cap_f for finite-horizon targets B in {0,1}^N on trees given by vertex types (floating point; P, cap by recursion).
A tree is (root type, children(k, t) -> list of (type, multiplicity)); multiplicities may be real for 'virtual' trees.
P: miss(v,y) for every prefix y in D_k.  cap: series-parallel law, resistance f(k)-f(k-1) on edges into level k, 1 at the root."""
import numpy as np, itertools, math
def analyse(N, member, q, root, children, ntypes):
    Y=((np.arange(2**N)[:,None]>>np.arange(N-1,-1,-1))&1).astype(np.int8)   # rows in lexicographic order
    inB=np.array([member(r) for r in Y]) if not getattr(member,'vec',False) else member(Y)
    D=[None]*(N+1); D[N]=inB
    for k in range(N-1,-1,-1): D[k]=D[k+1].reshape(-1,2).any(1)
    w1=[np.ones(1)]
    for k in range(N): w1.append((w1[-1][:,None]*np.array([1-q,q])).reshape(-1))
    p=np.array([(w1[k]*D[k]).sum() for k in range(N+1)])
    if p[N]==0: return None
    f=1/p
    hit=[inB.astype(float) for _ in range(ntypes)]     # hit(v,y), v at level k
    cond=[np.inf]*ntypes                               # conductance from v to the boundary below
    for k in range(N-1,-1,-1):
        av=[(h.reshape(-1,2)*np.array([1-q,q])).sum(1) for h in hit]
        nh=[];nc=[]
        for t in range(ntypes):
            lm=np.zeros(2**k); c=0.
            for (s,m) in children(k,t):
                with np.errstate(divide='ignore'): lm+=m*np.log1p(-np.minimum(av[s],1))
                r=f[k+1]-f[k]+(0 if cond[s]==np.inf else 1/cond[s])
                c=np.inf if r==0 else c+m/r
            nh.append(-np.expm1(lm)); nc.append(c)
        hit,cond=nh,nc
    P=hit[root][0]; cap=1/(1+(0 if cond[root]==np.inf else 1/cond[root]))
    return P,cap,p
def vec(f): f.vec=True; return f
perc=vec(lambda Y:Y.all(1))
def window(a): return vec(lambda Y:(np.abs(np.cumsum(2*Y.astype(int)-1,1))<=a).all(1))
positive=vec(lambda Y:(np.cumsum(2*Y.astype(int)-1,1)>=0).all(1))
def double(Y):    # x_{2n}=x_n
    N=Y.shape[1]; ok=np.ones(len(Y),bool)
    for n in range(1,N//2+1): ok&=Y[:,2*n-1]==Y[:,n-1]
    return ok
double.vec=True
def copy(Y):      # second half repeats the first half
    N=Y.shape[1]; return (Y[:,N//2:2*(N//2)]==Y[:,:N//2]).all(1)
copy.vec=True
def multicopy(Y): # blocks 2,4,8.. : (x_{m+1..2m}) = (x_{1..m}) for m=2,8
    ok=np.ones(len(Y),bool)
    for m in (1,3,7):
        if 2*m<=Y.shape[1]: ok&=(Y[:,m:2*m]==Y[:,:m]).all(1)
    return ok
multicopy.vec=True
def rare(Y):      # L = number of leading zeros; then L zeros must follow the next one: position-marked cost
    N=Y.shape[1]; L=np.argmax(Y,1); L[Y.sum(1)==0]=N; ok=np.ones(len(Y),bool)
    for i,l in enumerate(L):
        if l<N: ok[i]=Y[i,2*l+1:4*l+3].all()
    return ok
rare.vec=True
def sparse(Y): return Y[:,[i for i in (0,2,6,12) if i<Y.shape[1]]].all(1)
sparse.vec=True
targets=dict(percolation=perc,window2=window(2),positive=positive,doubling=double,copy=copy,multicopy=multicopy,rare=rare,sparse=sparse,
             union=vec(lambda Y:perc(Y)|(1-Y).all(1)|copy(Y)))
def tuned(p,c=1.): # virtual spherically symmetric tree with |Gamma_k| = max(1,(k+1)^c/p_k)-type growth
    g=[1.]
    for k in range(1,len(p)): g.append(max(g[-1],k**c/p[k]))
    return lambda k,t:[(0,g[k+1]/g[k])]
if __name__=="__main__":
    for name,B in targets.items():
        best=(0,)
        out=[]
        for N in (4,8,12,14):
            row=[]
            for q in (.5,.8):
                p=analyse(N,B,q,0,lambda k,t:[(0,1)],1)[2]
                trees={'tuned c=0':(tuned(p,0.),1),'tuned c=1':(tuned(p,1.),1),'binary':(lambda k,t:[(0,2)],1),
                 'fibonacci':(lambda k,t:[(0,1),(1,1)] if t==0 else [(0,1)],2),
                 '3-1':(lambda k,t:[(0,3),(1,1)] if t==0 else [(1,1)],2),
                 'late':(lambda k,t:[(0,1),(1,1)] if t==0 else [(1,2)],2),
                 'alternating':(lambda k,t:[(0,2 if (k//2)%2==0 else 1),(1,1)] if t==0 else [(1,1 if (k//2)%2==0 else 4)],2)}
                for tn,(ch,nt) in trees.items():
                    P,cap,_=analyse(N,B,q,0,ch,nt); row.append((P/cap,tn,q,P))
            m=max(row); out.append("N=%d: %.3f (%s,q=%.1f,P=%.2g)"%(N,m[0],m[1],m[2],m[3]))
        print("%-12s"%name," | ".join(out))
