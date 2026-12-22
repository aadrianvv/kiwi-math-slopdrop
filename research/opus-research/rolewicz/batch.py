# floating-point search: do four random plane norms embed? usage: batch.py seed seconds N
from slp import *
from phi import rounded
from proj import run as prun
import sys,time
rng=np.random.default_rng(int(sys.argv[1]));T=float(sys.argv[2]);N=int(sys.argv[3]);t0=time.time()
def shape():
    k=rng.integers(4)
    if k==0: return randpoly(rng.integers(2,7),rng)
    if k==1: return regular(rng.integers(2,8))
    if k==2: return rounded(rng,rng.integers(2,6),rng.integers(4,10),rng.choice([.3,.1,.02]))
    m=rng.integers(3,7);th=np.sort(rng.uniform(0,np.pi,m));V=np.c_[np.cos(th),np.sin(th)];return poly(V)
n=0;bad=[];badp=[];st=[]
while time.time()-t0<T:
    q=[shape() for _ in range(N)]
    t,s,B=best(q,rng,starts=30); st.append(s); n+=1
    if t>1+2e-6: bad.append((round(float(t),6),[p[0].round(4).tolist() for p in q]))
    if N==4:
        m=min_=9
        for _ in range(40):
            m=min(m,float(prun(q,rng)[0]))
            if m<1+2e-6:break
        if m>1+2e-6: badp.append((round(m,6),[len(p[0]) for p in q]))
print('N',N,'tested',n,'not embedded',len(bad),bad[:2],'max starts',max(st),'| 1-complemented form failures',len(badp),badp[:4])
