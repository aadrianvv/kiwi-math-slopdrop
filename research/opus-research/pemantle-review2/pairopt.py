# Deterministic form of the question.  theta = probability on pairs (ray of Gamma, cell path of B).
# J(theta)=sum over pairs agreeing..., E(marginal).  Maximise   A: minE_f(Gamma)/J(theta)   or   B: E_f(marg theta)/J(theta).
# usage: pairopt.py mode(A|B) shapeG shapeT depth starts seed ; shape = c2 (complete binary), cat (caterpillar), path
import sys; sys.path.insert(0,'/tmp/claude-0/s/312268495144/scratchpad/swarm/pemantle-review2/pylib')
import autograd.numpy as np, numpy as onp
from autograd import value_and_grad
from scipy.optimize import minimize
def par(shape,n):
    P=[]
    for k in range(1,n+1):
        if shape=='path': P.append([0])
        elif shape=='c2': P.append([i//2 for i in range(2**k)])
        elif shape=='c3': P.append([i//3 for i in range(3**k)])
        else: P.append([0]+list(range(1,k))+[0])
    return P
def inc(P):
    A=[]; prev=1
    for p in P:
        a=onp.zeros((prev,len(p))); a[p,range(len(p))]=1; A.append(a); prev=len(p)
    return A
def setup(sg,st,n):
    AG,AT=inc(par(sg,n)),inc(par(st,n)); ng=[a.shape[1] for a in AG]; nt=[a.shape[1] for a in AT]
    np0=[a.shape[0] for a in AT]; N=sum(ng)+sum(nt)+sum(np0)+ng[-1]*nt[-1]   # one slack variable per parent cell
    def unpack(x):
        i=0; r=[];w=[]
        for g in ng: r.append(1/(1+np.exp(x[i:i+g]))); i+=g      # r=1/m in (0,1)
        for k,t in enumerate(nt):
            z=x[i:i+t]; q=x[i+t:i+t+np0[k]]; s=np.dot(AT[k],np.exp(z))+np.exp(q); w.append(np.exp(z)/np.dot(AT[k].T,s)); i+=t+np0[k]
        th=np.exp(x[i:]-np.max(x[i:])); return r,w,(th/np.sum(th)).reshape(ng[-1],nt[-1])
    def vals(x):
        r,w,th=unpack(x); lam=[np.ones(1)]; f=[1.]; mult=[np.ones(1)]
        for k in range(n):
            lam.append(np.dot(AT[k].T,lam[-1])*w[k]); f.append(1/np.sum(lam[-1])); mult.append(np.dot(AG[k].T,mult[-1])*r[k])
        J=np.sum(mult[n]*np.sum(th**2/lam[n],1)); E=f[n]*np.sum(mult[n]*np.sum(th,1)**2); M=f[n]*np.ones(ng[-1]); t=th
        for k in range(n-1,-1,-1):
            c=np.dot(t,AT[k].T); u=np.dot(AG[k],c)
            d=np.dot(AG[k],(r[k]*(c.T**2)).T)
            J=J+np.sum(mult[k]*np.sum((u**2-d)/lam[k],1))
            nu=np.sum(u,1); E=E+f[k]*np.sum(mult[k]*(nu**2-np.dot(AG[k],r[k]*np.sum(c,1)**2)))
            M=f[k]+1/np.dot(AG[k],1/(r[k]*(M-f[k]+1e-12))); t=u
        return M[0],E,J
    return N,vals,unpack
if __name__=="__main__":
    mode,sg,st=sys.argv[1:4]; n,starts,seed=map(int,sys.argv[4:7]); rng=onp.random.default_rng(seed)
    N,vals,unpack=setup(sg,st,n); best=(0,None)
    def obj(x):
        M,E,J=vals(x); return -np.log((M if mode=='A' else E)/J)+1e-7*np.sum(x**2)
    vg=value_and_grad(obj)
    for s in range(starts):
        x=rng.normal(size=N)*rng.uniform(.3,3)
        try: o=minimize(vg,x,jac=True,method='L-BFGS-B',bounds=[(-25,25)]*N,options=dict(maxiter=1500,maxfun=2500))
        except Exception as e: continue
        M,E,J=vals(o.x); v=(M if mode=='A' else E)/J
        if v>best[0]: best=(v,o.x,M,E,J)
    v,x,M,E,J=best; print(f"{mode} G={sg} T={st} n={n} BEST {v:.5f} minE={M:.4f} E(marg)={E:.4f} J={J:.4f}",flush=True)
    if len(sys.argv)>7:
        r,w,th=unpack(x); onp.set_printoptions(precision=3,suppress=True,linewidth=170)
        for k in range(n): print(k+1,'m',1/onp.array(r[k]),'w',onp.array(w[k]))
        print(onp.array(th))
