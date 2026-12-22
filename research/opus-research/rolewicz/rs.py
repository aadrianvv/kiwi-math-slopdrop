from slp import *
import sys,time,itertools
def bd(E,th):
    u=np.array([np.cos(th),np.sin(th)]); return u/np.abs(E@u).max()
def qof(E,th,t):
    p=bd(E,th); lo,hi=0.,np.pi
    for _ in range(48):
        m=(lo+hi)/2; q=bd(E,th+m)
        if np.abs(E@(p-q)).max()>2*t: hi=m
        else: lo=m
    return p,bd(E,th+lo)
def sup(E,x):
    v=E@x;k=np.abs(v).argmax();return E[k]*np.sign(v[k])
def dat(E,th,t):
    p,q=qof(E,th,t); e=(p-q)/(2*t); m=(p+q)/2
    return sup(E,p)@(t*e), -(sup(E,q)@(t*e)), sup(E,e)@m, p,q
def roots(P,t,mode,n=120):
    E=P[1]; f=lambda th:(lambda d:d[2] if mode=='b' else d[0]-d[1])(dat(E,th,t))
    g=np.linspace(0,np.pi,n+1)+.0123; v=[f(x) for x in g]; out=[]
    for k in range(n):
        if v[k]==0 or v[k]*v[k+1]<0:
            lo,hi=g[k],g[k+1]
            for _ in range(40):
                m=(lo+hi)/2
                if f(m)*v[k]>0: lo=m
                else: hi=m
            out.append(hi)
    return out
PL=[np.array([[1,0],[0,1],[0,1.]]),np.array([[1,0],[0,-1],[0,1.]]),np.array([[0,1],[1,0],[0,1.]]),np.array([[0,-1],[1,0],[0,1.]])]
def plc(i,p,q,flip=False):
    # map p->(1,1), q->(-1,1) (flip: reflect x)
    T=np.array([[1,-1],[1,1.]]) if not flip else np.array([[-1,1],[1,1.]])
    return PL[i]@T@np.linalg.inv(np.c_[p,q])
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]));mode=sys.argv[2];t0=time.time()
    S=regular(2);H=regular(3);O=regular(4);C=regular(8)
    cases=[[S,H,O,C],[S,S,H,H],[S,C,C,C]]+[[randpoly(rng.integers(2,6),rng) for _ in range(4)] for _ in range(60)]
    ts=np.linspace(.3,.75,10)
    for q in cases:
        rt=[[roots(P,t,mode) for t in ts] for P in q]; best=(9,)
        for (i,j,k,l) in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
            for a,t in enumerate(ts):
                for b,s in enumerate(ts):
                    if t+s>1.15 or t+s<.6: continue
                    L=[rt[i][a],rt[j][a],rt[k][b],rt[l][b]]
                    if min(map(len,L))==0: continue
                    for _ in range(5):
                        th=[x[rng.integers(len(x))] for x in L]
                        W=[plc(n,*qof(q[z][1],th[n],[t,t,s,s][n]),rng.random()<.5) for n,z in enumerate((i,j,k,l))]
                        m=merit(W,[q[z] for z in (i,j,k,l)])
                        if m<best[0]: best=(m,(i,j,k,l),round(t,2),round(s,2))
        print(mode,[len(p[0]) for p in q],best,flush=True)
        if time.time()-t0>200:break
