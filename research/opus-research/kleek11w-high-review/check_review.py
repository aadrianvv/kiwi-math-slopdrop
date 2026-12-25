#!/usr/bin/env python3
"""Referee's checks for ../kleek11w-high/PROOF.md (floating point; not a proof).
A: every 'for large n' inequality of the proof, as printed, on a grid of ln n.
B: smallest n at which the first-moment bound beats n+1, with free parameters,
   for R = 4/s^4 (Lemma 2 as printed) and R = 4/s^2 (sharper Lemma 2').
C: Lemma 2' on random instances.   D: the mechanism in small dimension by LP."""
import numpy as np
from math import log,exp,sqrt,ceil,floor,inf
from scipy.optimize import linprog
# --- A. L = ln n; everything divided by a suitable power of n
def A(L):
    n=exp(L); r=sqrt(n)
    j=40*n/L+1; R=4*r+1; c=40*n/L-R          # j over-, c under-estimated
    a={}
    a['j<n']=j<n
    a['c>=20n/ln n']=c>=20*n/L
    x=log(exp(1)*20**-1*L)-L/4               # ln of the majorant (e/20) n^(-1/4) ln n
    a['majorant<=n^(-1/5)']=x<=-L/5+1e-12
    a['p<=e^(-n/2)']=2*log(2)+R*(3*L+1e-9)/n-2<=-.5
    a['2R+1<=9sqrt n']=2*R+1<=9*r
    a['T-sum']=log(2)-r/144<=-1
    a['net*2e^(-N/32)<1']=2*(1.75*L+log(320))+log(2)/n**2<n/32
    return [k for k,v in a.items() if not v]
for L in (10,12,20,30,39,41,42,50,80,81,100,200,300): print("A  ln n =",L,"fails:",A(L) or "none")
# --- B.
def ok(n,j,s2,p4,b):
    k=2*(n-j)+1; R=ceil(4/s2**2) if p4 else ceil(4/s2); c=j-R
    if c<1: return False
    be=n*s2/c
    if be>=1: return False
    N=n**b; d=n**-1.5/8; mu=s2*d/8; net=n*k*log(1+4/mu)+log(4)
    lt=c/2*(1-be+log(be))                       # Dasgupta-Gupta form
    lp=k*log(2)+R*log(N+1)+lt; m=8*(2*R+1)      # tau >= N/m
    return net<N/32 and net < -(N/m)*(lp+1+log(2*m))   # C(N,tau)<=(eN/tau)^tau
def best(n,p4):
    b=0
    for f in np.linspace(.01,.6,119):
        j=int(n*f)
        for s2 in np.exp(np.linspace(log(1e-14),log(.3),160)):
            if any(ok(n,j,s2,p4,q) for q in (3,4)): return 2*(n-j)+2
    return None
for p4 in (True,False):
    for e in (3,4,5,6,7,8,9,10,12,16,20): 
        w=best(10**e,p4); print("B ","R=4/s^4" if p4 else "R=4/s^2","n=1e%d"%e,"no bound" if w is None else "wC >= %.3f n %s"%(w/10**e,"(> n+1)" if w>10**e+1 else ""))
# --- C.
rng=np.random.default_rng(1); worst=0
for t in range(300):
    n=50; y=np.zeros(n); y[0]=1; Z=rng.normal(size=(200,n))+np.outer(np.ones(200),y)*rng.uniform(0,8); Z/=np.linalg.norm(Z,axis=1)[:,None]
    B=np.zeros((0,n)); m=y.copy(); a=0
    while a<49:
        i=(Z@m).argmax()
        if Z[i]@m<m@m/2: break
        B=np.vstack([B,Z[i]]); q=np.linalg.qr(B.T)[0]; m=y-q@(q.T@y); a+=1
        assert 1/(m@m)>=1+a/4-1e-6
print("C  1/|m_a|^2 >= 1+a/4 in all 300 runs")
# --- D.
def missed(Y,X,tries):
    """a pair (y,m) of conv(+-Y), y unique maximiser of m, missed by X, or None"""
    P=np.vstack([Y,-Y])
    S=(P@X.T>0); order=np.argsort(S.sum(1))[:tries]; n=Y.shape[1]
    for l in order:
        y=P[l]; Q=np.delete(P,l,0)
        A=np.vstack([np.hstack([Q-y,np.ones((len(Q),1))]),np.hstack([X[S[l]],np.ones((S[l].sum(),1))])])
        r=linprog([0]*n+[-1],A_ub=A,b_ub=np.zeros(len(A)),bounds=[(-1,1)]*n+[(None,1)],method='highs')
        if r.status==0 and r.x[-1]>1e-7:
            m=r.x[:n]; h=np.minimum(X@y,X@m); assert (h<0).all() and (Q@m).max()<y@m; return l
    return None
for n,N in ((3,40),(5,100),(8,250),(12,400)):
    for k in sorted({n+1,(3*n)//2,2*n-2,2*n-1}):
        c1=c2=0; T=12
        for t in range(T):
            Y=rng.normal(size=(N,n)); Y/=np.linalg.norm(Y,axis=1)[:,None]
            X=rng.normal(size=(k,n)); X/=np.linalg.norm(X,axis=1)[:,None]; c1+=missed(Y,X,60) is not None
            q=np.linalg.qr(rng.normal(size=(n,n)))[0]; X=np.vstack([q,-q])[:k]+1e-3*rng.normal(size=(k,n)); c2+=missed(Y,X,60) is not None
        print("D  n=%d N=%d k=%d: missed pair found for random X %d/%d, for k of the vectors +-e_i %d/%d"%(n,N,k,c1,T,c2,T))
