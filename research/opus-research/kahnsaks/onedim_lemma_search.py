# T in level form. rows r=1..t. M[r][k]=P(X>=k) for r-th largest; S_r(k) decreasing in r,k; S(k) majorizes M(k).
# Y^(r)>=k iff A_k>=r (k<=r), A_{k+1}>=r (k>r).  maximise sum_r H(Y^(r)).
import numpy as np, itertools, sys
from scipy.optimize import minimize, linprog
def ent(q): q=np.maximum(q,1e-300); return -(q*np.log(q)).sum()
def solve_levels(mus):
    mus=np.array(mus); t=len(mus); 
    M=np.array([[mu[k-1:].sum() for k in range(2,t+2)] for mu in mus]); M=-np.sort(-M,axis=0) # sorted per level
    n=t*t; ix=lambda r,k:(r-1)*t+(k-2)
    # cells: linear map
    rows=[];con=[]
    for r in range(1,t+1):
        ks=[k for k in range(2,t+2) if k!=r+1]
        prev=None
        for k in ks+[None]:
            a=np.zeros(n);c=0
            if prev is None:c=1
            else:a[ix(r,prev)]+=1
            if k is not None:a[ix(r,k)]-=1
            rows.append(a);con.append(c);prev=k
    L=np.array(rows);c=np.array(con)
    G=[];g=[]
    for r in range(1,t+1):
        for k in range(2,t+2):
            a=np.zeros(n);b=0
            a[ix(r,k)]=1
            if k<=t:a[ix(r,k+1)]=-1
            G.append(a);g.append(0)
            a=np.zeros(n);a[ix(r,k)]=-1;b=0
            if r>1:a[ix(r-1,k)]=1
            else:b=1
            G.append(a);g.append(b)
            if r<t:
                a=np.zeros(n)
                for s in range(1,r+1):a[ix(s,k)]=1
                G.append(a);g.append(-M[:r,k-2].sum())
    G=np.array(G);g=np.array(g)
    Aeq=np.array([[1. if j%t==k else 0. for j in range(n)] for k in range(t)]);be=M.sum(0)
    def f(s):
        q=np.maximum(L@s+c,1e-14);return (q*np.log(q)).sum(), L.T@(np.log(q)+1)
    r=minimize(f,M.ravel(),jac=True,method='SLSQP',constraints=[{'type':'ineq','fun':lambda s:G@s+g,'jac':lambda s:G},{'type':'eq','fun':lambda s:Aeq@s-be,'jac':lambda s:Aeq}],options={'maxiter':500,'ftol':1e-13})
    viol=min((G@r.x+g).min(),-abs(Aeq@r.x-be).max())
    return -r.fun, r.x.reshape(t,t), viol
def solve_full(mus):
    mus=np.array(mus);t=len(mus);X=np.array(list(itertools.product(range(1,t+2),repeat=t)));S=-np.sort(-X,axis=1)
    Y=np.array([[s if s<=r+1 else s-1 for r,s in enumerate(row)] for row in S])
    Aeq=np.array([(X[:,i]==x).astype(float) for i in range(t) for x in range(1,t+2)]);be=mus.ravel()
    C=np.array([(Y[:,r]==y).astype(float) for r in range(t) for y in range(1,t+1)])
    # Frank-Wolfe w/ dual gap, fully corrective by SLSQP on small active set
    act=[];lam=None
    def lp(cost):
        z=linprog(cost,A_eq=Aeq,b_eq=be,bounds=(0,None),method='highs');return z.x
    act=[lp(np.random.rand(len(X))) for _ in range(3)]
    for it in range(60):
        P=np.array(act);Q=P@C.T
        f=lambda l:(np.sum(np.maximum(l@Q,1e-14)*np.log(np.maximum(l@Q,1e-14))),Q@(np.log(np.maximum(l@Q,1e-14))+1))
        r=minimize(f,np.full(len(act),1/len(act)),jac=True,bounds=[(0,1)]*len(act),constraints=[{'type':'eq','fun':lambda l:l.sum()-1,'jac':lambda l:np.ones(len(l))}],method='SLSQP',options={'ftol':1e-13,'maxiter':300})
        q=np.maximum(r.x@Q,1e-14);gr=np.log(q)+1;v=lp(C.T@gr);gap=gr@(r.x@Q)-gr@(C@v)
        if gap<1e-7:break
        act.append(v)
    return -r.fun,gap
if __name__=="__main__":
    rng=np.random.default_rng(0)
    for t in (1,2,3):
        for _ in range(6):
            mus=rng.dirichlet(np.ones(t+1)*rng.choice([.3,1,4]),size=t)
            a,S,v=solve_levels(mus);b,gap=solve_full(mus)
            print(t,round(a,6),round(b,6),'viol %.1e gap %.1e'%(v,gap),'slack',round(a-sum(map(ent,mus))+t*np.log(1+1/t),5))
    for t in (2,3,4,5,6):
        w=9;arg=None
        for _ in range(400 if t<5 else 120):
            mode=rng.integers(4)
            if mode==0: mus=rng.dirichlet(np.ones(t+1)*rng.choice([.2,.5,1,4,30]),size=t)
            elif mode==1: mus=np.tile(rng.dirichlet(np.ones(t+1)*rng.choice([.2,.5,1,4,30])),(t,1))
            else:
                mus=[]
                for i in range(t):
                    a,b=np.sort(rng.integers(0,t+1,2)); 
                    u=np.zeros(t+1);u[a:b+1]=1;mus.append(u/u.sum())
                if mode==3: mus=[mus[0]]*t
                mus=np.array(mus)
            a,S,v=solve_levels(mus)
            if v<-1e-7: continue
            s=a-sum(map(ent,mus))+t*np.log(1+1/t)
            if s<w and np.abs(mus-1/(t+1)).max()>.03:w=s;arg=mus
        print('t',t,'min slack',w,np.round(arg,3).tolist(),flush=True)
