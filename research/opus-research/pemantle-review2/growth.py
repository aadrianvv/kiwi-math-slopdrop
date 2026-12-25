# (1) growth with depth of A = minE_f/J ;  (2) gradient search for P*minE_f above the Bernoulli value, started from the A-optimum.
import sys; sys.path.insert(0,'/home/user/kiwi-math-slopdrop/research/opus-research/pemantle-review2')
import pairopt as P, numpy as onp, autograd.numpy as np
from autograd import value_and_grad
from scipy.optimize import minimize
sg,st,n,starts,seed=sys.argv[1],sys.argv[2],*map(int,sys.argv[3:6])
N,vals,unpack=P.setup(sg,st,n); AG,AT=P.inc(P.par(sg,n)),P.inc(P.par(st,n)); rng=onp.random.default_rng(seed)
def prob(x):
    r,w,_=unpack(x); h=np.ones((AG[-1].shape[1],AT[-1].shape[1]))
    for k in range(n-1,-1,-1):
        s=np.dot(h*w[k],AT[k].T); h=1-np.exp(np.dot(AG[k],(np.log(1-s*(1-1e-13)).T/r[k]).T))
    return h[0,0]
def fA(x): M,E,J=vals(x); return -np.log(M/J)
def fP(x): return -np.log(vals(x)[0]*prob(x))
gA,gP=value_and_grad(fA),value_and_grad(fP)
def opt(g,x,it): return minimize(g,x,jac=True,method='L-BFGS-B',bounds=[(-25,25)]*N,options=dict(maxiter=it,maxfun=it))
R=[]
for s in range(starts):
    x=rng.normal(size=N)*rng.uniform(.5,2.5); o=opt(gA,x,1500); R.append((float(onp.exp(-o.fun)),o.x))
R.sort(key=lambda t:-t[0]); print(f"n={n} {sg}/{st}: A-ratio top {[round(r[0],4) for r in R[:5]]}",flush=True)
pr=[]
for v,x in R[:4]:
    o=opt(gP,x,2500); pr.append((round(float(onp.exp(-fP(x))),4),round(float(onp.exp(-o.fun)),5)))
print("   P/cap at A-optimum -> after climbing:",pr,flush=True)
