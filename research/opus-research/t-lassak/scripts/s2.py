import numpy as np,sys,time,itertools
from math import pi
from w import score
def close(gens,mx=400):
    d=gens[0].shape[0]; G=[np.eye(d)]; seen={tuple(np.round(np.eye(d).ravel(),5)+0.)}
    i=0
    while i<len(G):
        for g in gens:
            h=G[i]@g; k=tuple(np.round(h.ravel(),5)+0.)
            if k not in seen: seen.add(k); G.append(h)
        i+=1
        if len(G)>mx: raise Exception('big')
    return np.array(G)
def perm(p,sgn=1):
    n=len(p); M=np.zeros((n,n)); 
    for i,j in enumerate(p): M[j,i]=1
    return sgn*M
def stdrep(M):
    n=M.shape[0]; # orthonormal basis of sum-zero
    Q=np.linalg.qr(np.c_[np.ones(n),np.eye(n)[:,:n-1]])[0][:,1:]
    return Q.T@M@Q
def rot(ax,t):
    ax=np.array(ax,float);ax/=np.linalg.norm(ax);K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]])
    return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K
ph=(1+5**.5)/2
def cyc(n): return list(range(1,n))+[0]
GR={
'T':[rot((1,1,1),2*pi/3),rot((0,0,1),pi)],
'Td':[rot((1,1,1),2*pi/3),-rot((0,0,1),pi/2)],
'O':[rot((1,1,1),2*pi/3),rot((0,0,1),pi/2)],
'I':[rot((0,1,ph),2*pi/5),rot((1,1,1),2*pi/3)],
'F20':[stdrep(perm(cyc(5))),stdrep(perm([0,2,4,1,3]))],
'F20s':[stdrep(perm(cyc(5))),stdrep(perm([0,2,4,1,3],-1))],
'D5':[stdrep(perm(cyc(5))),stdrep(perm([0,4,3,2,1]))],
'A5':[stdrep(perm(cyc(5))),stdrep(perm([1,2,0,3,4]))],
'F21':[stdrep(perm(cyc(7))),stdrep(perm([0,2,4,6,1,3,5]))],
'F42':[stdrep(perm(cyc(7))),stdrep(perm([0,3,6,2,5,1,4]))],
}
for n in (5,7,9,11): GR['D%dh3'%n]=[rot((0,0,1),2*pi/n),rot((1,0,0),pi)]
if __name__=='__main__':
    T=float(sys.argv[2]); rng=np.random.default_rng(int(sys.argv[3]))
    for name in sys.argv[1].split(','):
        G=close(GR[name]); d=G.shape[1]; t0=time.time(); best=(0,None); n=0
        sc=lambda v: score((G@v)[np.unique(np.round(G@v,7),axis=0,return_index=True)[1]])
        while time.time()-t0<T:
            v=rng.normal(size=d); v/=np.linalg.norm(v); 
            try: s=sc(v)[0]
            except Exception: continue
            st=.2
            for _ in range(60):
                if time.time()-t0>T: break
                w=v+st*rng.normal(size=d); w/=np.linalg.norm(w); 
                try: sw=sc(w)[0]
                except Exception: continue
                n+=1
                if sw>s: s,v=sw,w; st*=1.3
                else: st*=.85
            if s>best[0]: best=(s,v)
        print(name,d,len(G),n,best,flush=True)
