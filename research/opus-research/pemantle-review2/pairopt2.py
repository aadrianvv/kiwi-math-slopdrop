# Structured starts for pairopt: hand-made non-concavity example and lock-and-key spines, then L-BFGS + noise.
import sys; sys.path.insert(0,'/home/user/kiwi-math-slopdrop/research/opus-research/pemantle-review2')
import pairopt as P
import numpy as onp, autograd.numpy as np
from autograd import value_and_grad
from scipy.optimize import minimize
import pairopt as P
def run(mode,sg,st,n,x0s,seed=0,noise=.3,tries=6,it=3000):
    N,vals,unpack=P.setup(sg,st,n); rng=onp.random.default_rng(seed)
    def obj(x): M,E,J=vals(x); return -np.log((M if mode=='A' else E)/J)
    vg=value_and_grad(obj); best=(0,)
    for x0 in x0s(N):
        a=float(onp.exp(-obj(x0)))
        for s in range(tries):
            x=onp.clip(x0+(noise*rng.normal(size=N) if s else 0),-29,29)
            o=minimize(vg,x,jac=True,method='L-BFGS-B',bounds=[(-30,30)]*N,options=dict(maxiter=it,maxfun=it))
            v=float(onp.exp(-o.fun))
            if v>best[0]: M,E,J=vals(o.x); best=(v,a,float(M),float(E),float(J),o.x)
    print(f"{mode} G={sg} T={st} n={n}: start {best[1]:.4f} -> best {best[0]:.5f} (minE={best[2]:.4f} E={best[3]:.4f} J={best[4]:.4f})",flush=True); return best,unpack
def hand(N):   # depth 3: root - v - {c1 (many copies below), c2}; first label chooses profile (1,0) or (1/2,1/2)
    lm=[onp.full(2,-12.),onp.full(4,-12.),onp.full(8,-12.)]; lm[2][0]=12
    o=-14.
    w=[onp.array([0,0,o]), onp.array([0,o,0,o, o,0.]), onp.array([o,o,o,o,0,o,o,o, 0,0,o,0.])]
    th=onp.full((8,8),-16.); th[0,0]=0; th[0,4]=-1; th[2,4]=-1
    return [onp.concatenate(lm+w+[th.ravel()])]
def spine(eps,al,n):
    def f(N):
        x=[]
        for k in range(1,n+1):
            r=onp.full(k+1,-12.); r[-1]=12; x.append(r)          # node order: spine, sides 1..k ; new side has many copies
        for k in range(1,n+1):
            z=onp.zeros(k+1); z[0]=onp.log((1-al)/al); 
            for j in range(1,k): z[j]=0
            slack=onp.full(k,3.); slack[0]=-14.; x.append(onp.append(z,slack))   # side cells almost die
        th=onp.full((n+1,n+1),-22.); nu=1-eps
        th[1,:]=-22; th[1,0]=onp.log(eps)
        for i in range(1,n): th[i+1,i]=onp.log(nu*eps); nu*=1-eps
        th[0,0]=onp.log(nu); x.append(th.ravel()); return [onp.concatenate(x)]
    return f
if __name__=="__main__":
    which=sys.argv[1]
    if which=='hand':
        for m in 'AB': run(m,'c2','c2',3,hand,noise=1.)
    else:
        n=int(sys.argv[2])
        for m in 'AB': run(m,'cat','cat',n,lambda N:sum((spine(e,a,n)(N) for e,a in ((.1,.2),(.2,.4),(.3,.3))),[]),tries=3)
