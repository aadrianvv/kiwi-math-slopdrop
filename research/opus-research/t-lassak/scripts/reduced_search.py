import numpy as np,sys,time,itertools
from scipy.spatial import ConvexHull
from scipy.linalg import block_diag as bd, null_space
from s2 import close,rot,GR,perm,stdrep
from math import pi
def multi(orbs,gam=.03,full=False):
    V=np.concatenate(orbs); lab=np.concatenate([np.full(len(o),i) for i,o in enumerate(orbs)])
    d=V.shape[1]; hv=ConvexHull(V); vs=np.zeros(len(V),bool); vs[hv.vertices]=1
    keep=[i for i in range(len(orbs)) if vs[lab==i].any()]
    m=np.isin(lab,keep); V=V[m];lab=lab[m];N=len(V)
    D=(V[:,None,:]-V[None,:,:]).reshape(-1,d); D=D[np.arange(N*N)%(N+1)!=0]
    h=ConvexHull(D); dist=-h.equations[:,-1]; U=h.equations[:,:-1]
    w=dist.min(); U=U[dist<w*1.6]; dist=dist[dist<w*1.6]
    S=V@U.T; so=np.sort(S,axis=0); one=so[-1]-so[-2]>gam*w; am=lab[S.argmax(0)]
    r=0
    for i in keep:
        q=one&(am==i); x=dist[q].min()/w-1 if q.any() else 1.
        r+=x
    if full: return r,V,lab
    return r
rot2=lambda t:np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]])
ref=np.diag([1.,-1]); I1=np.eye(1); I2=np.eye(2); sw=np.array([[0,1.],[1,0]])
R=lambda n:rot2(2*pi/n)
def G4():
    g={}
    g['D3xD3']=[bd(R(3),I2),bd(ref,I2),bd(I2,R(3)),bd(I2,ref)]
    g['D3wr2']=g['D3xD3']+[np.kron(sw,I2)]
    g['D3wr2m']=g['D3xD3']+[np.block([[np.zeros((2,2)),I2],[-I2,np.zeros((2,2))]])]
    g['D3xD5']=[bd(R(3),I2),bd(ref,I2),bd(I2,R(5)),bd(I2,ref)]
    g['D3xV']=[bd(R(3),I2),bd(ref,I2),bd(I2,ref),bd(I2,-ref)]
    g['D5xV']=[bd(R(5),I2),bd(ref,I2),bd(I2,ref),bd(I2,-ref)]
    g['D3xm']=[bd(R(3),I2),bd(ref,I2),bd(I2,ref)]
    g['D3S4']=[bd(R(3),I2),bd(ref,I2),bd(-I2,sw@ref)]
    g['D3S4b']=[bd(R(3),I2),bd(ref,I2),bd(-I2,ref),bd(I2,-ref)]
    g['D3S4c']=[bd(R(3),I2),bd(ref,I2),bd(-I2,sw@ref),bd(-I2,ref)]
    g['D3xD4']=[bd(R(3),I2),bd(ref,I2),bd(I2,R(4)),bd(I2,ref)]
    g['D3dia']=[bd(R(3),R(3)),bd(ref,ref)]
    g['D3dia-']=[bd(R(3),R(3)),bd(ref,-ref)]
    g['D5a']=[bd(R(5),R(5)@R(5)),bd(ref,ref)]
    g['F20']=GR['F20'];g['F20s']=GR['F20s'];g['A5']=GR['A5']
    g['S5']=[stdrep(perm([1,2,3,4,0])),stdrep(perm([1,0,2,3,4]))]
    g['A4x1']=[bd(m,I1) for m in GR['T']]
    g['S4x1']=[bd(m,I1) for m in GR['Td']]
    g['S4-1']=[bd(GR['Td'][0],I1),bd(GR['Td'][1],-I1)]
    g['Td-d']=[bd(m,I1) for m in GR['Td']]+[bd(-np.eye(3),-I1)][:0]+[bd(np.eye(3),-I1)]
    g['D7a']=[bd(R(7),R(7)@R(7)),bd(ref,ref)]
    g['D7b']=[bd(R(7),R(7)@R(7)@R(7)),bd(ref,ref)]
    g['D8s']=[bd(R(8),R(8)@R(8)@R(8)),]
    g['Q3']=[bd(R(3),I2),bd(I2,R(3))]
    return g
def types(G):
    d=G.shape[1]; T={d:[np.eye(d)]} ; out=[np.eye(d)]; seen=[np.eye(d)]
    fix=lambda els:null_space(np.concatenate([g-np.eye(d) for g in els]))
    L=[g for g in G if np.abs(g-np.eye(d)).max()>1e-9]
    cand=[[g] for g in L]+([[a,b] for a in L[:30] for b in L[:30]])
    for c in cand:
        B=fix(c)
        if B.shape[1]==0: continue
        Pm=B@B.T
        if any(np.abs(Pm-S).max()<1e-8 for S in seen): continue
        # reduce by conjugacy
        conj=False
        for g in G:
            X=g@Pm@g.T
            if any(np.abs(X-S).max()<1e-8 for S in seen): conj=True;break
        if conj: continue
        seen.append(Pm); out.append(B)
    return out
def orb(G,v):
    O=G@v; return O[np.unique(np.round(O,8),axis=0,return_index=True)[1]]
def run(name,gens,T,rng,maxN=45,maxp=11,maxo=5):
    G=close(gens); d=G.shape[1]; ty=types(G); sz=[len(orb(G,B@np.random.normal(size=B.shape[1]))) for B in ty]
    print(name,len(G),'types',[(B.shape[1],s) for B,s in zip(ty,sz)],flush=True)
    t0=time.time();best=(9,);hits=0;c=0
    while time.time()-t0<T:
        k=rng.integers(1,maxo+1); ch=rng.integers(0,len(ty),k)
        if sum(sz[i] for i in ch)>maxN or sum(ty[i].shape[1] for i in ch)>maxp or sum(sz[i] for i in ch)<d+3: continue
        Bs=[ty[i] for i in ch]; ps=[B.shape[1] for B in Bs]; n=sum(ps); cut=np.cumsum(ps)[:-1]
        def f(x):
            try: return multi([orb(G,B@y) for B,y in zip(Bs,np.split(x,cut))])
            except Exception: return 9.
        x=np.concatenate([(lambda z:z/np.linalg.norm(z)*(.7+.5*rng.random()))(rng.normal(size=p)) for p in ps]); fx=f(x); st=.3
        for it in range(300):
            if st<1e-6 or time.time()-t0>T: break
            if it==60 and fx>.6 : break
            y=x+st*rng.normal(size=n)*(rng.random(n)<.6); g=f(y); c+=1
            if g<fx: x,fx=y,g; st*=1.6
            else: st*=.9
        if fx<best[0]: best=(fx,[sz[i] for i in ch],x)
        if fx<2e-3:
            hits+=1; print('  HIT',name,fx,[sz[i] for i in ch],[list(np.round(B@y,6)) for B,y in zip(Bs,np.split(x,cut))],flush=True)
            if hits>4: break
    print(name,'best',best[:2],c,flush=True)
if __name__=='__main__':
    rng=np.random.default_rng(int(sys.argv[1])); T=float(sys.argv[2])
    if sys.argv[3]=='3':
        S4=np.array([[0,-1,0],[1,0,0],[0,0,-1.]])
        run('D2d',[S4,np.diag([1.,-1,1])],T,rng)
    else:
        g=G4()
        for n in (sys.argv[4].split(',') if len(sys.argv)>4 else g): 
            try: run(n,g[n],T,rng)
            except Exception as e: print(n,'ERR',e,flush=True)
