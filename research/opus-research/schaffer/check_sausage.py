"""Floating-point exploration only (no part of any proof): search for congruent sausages of radius 1
whose boundaries meet in a disconnected set. The set S = dK cap dL is connected if both dK cap L and dK minus int L are
connected (dK is a sphere). For random placements the script reports the depth of a second component of either set, after
enlarging the set by eta to absorb necks the grid cannot resolve. Zero means none was found.
Run: ulimit -v 1500000; nice python check_sausage.py SEED PLACEMENTS_PER_LENGTH ETA     (used: 2 3000 0.004)"""
import numpy as np, sys
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
rng=np.random.default_rng(int(sys.argv[1])); N=int(sys.argv[2])
def mesh(l,n=96):
    ph=2*np.pi*np.arange(n)/n; h=2*np.pi/n
    prof=[]
    m=n//4
    for i in range(m): t=np.pi/2*(1-(i+.5)/m); prof.append((np.cos(t),l+np.sin(t)))
    k=max(2,int(round(l/h))+1)
    for z in np.linspace(l,0,k): prof.append((1.,z))
    for i in range(m)[::-1]: t=np.pi/2*(1-(i+.5)/m); prof.append((np.cos(t),-np.sin(t)))
    prof=np.array(prof); R=len(prof)
    P=np.stack([np.outer(prof[:,0],np.cos(ph)),np.outer(prof[:,0],np.sin(ph)),np.repeat(prof[:,1:2],n,1)],-1).reshape(-1,3)
    P=np.vstack([P,[[0,0,l+1],[0,0,-1]]])
    id=np.arange(R*n).reshape(R,n); E=[]
    E+=list(zip(id.ravel(),np.roll(id,-1,1).ravel())); E+=list(zip(id[:-1].ravel(),id[1:].ravel()))
    E+=[(R*n,x) for x in id[0]]+[(R*n+1,x) for x in id[-1]]
    return P,np.array(E)
def dist(P,b,c):
    d=c-b; t=np.clip((P-b)@d/max(d@d,1e-30),0,1); return np.linalg.norm(P-b-t[:,None]*d,axis=1)
def comps(E,mask):
    idx=np.flatnonzero(mask)
    if len(idx)==0: return []
    new=-np.ones(len(mask),int); new[idx]=np.arange(len(idx))
    e=E[mask[E[:,0]]&mask[E[:,1]]]
    k,lab=connected_components(coo_matrix((np.ones(len(e)),(new[e[:,0]],new[e[:,1]])),shape=(len(idx),)*2),False)
    return [idx[lab==i] for i in range(k)]

eta=float(sys.argv[3])
for l in [.1,.3,.5,.7,.9,1,1.2,1.5,2,2.5,5]:
    P,E=mesh(l); worst=[0,0]; arg=[None,None]
    for _ in range(N):
        d=rng.normal(size=3)*rng.choice([.05,1],size=3); d/=np.linalg.norm(d)
        a=np.array([0,0,rng.uniform(-.3,l+.3)]); off=rng.normal(size=3)*rng.choice([.02,.2,.7]); s=rng.uniform(-.1,1.1)*l
        b=a+off-s*d; c=b+l*d
        g=dist(P,b,c)-1
        for w,h in ((0,g),(1,-g)):
            C=comps(E,h<=eta)     # enlarged set; a component counts if it reaches depth eta
            dep=sorted([-h[x].min() for x in C])
            if len(dep)>1 and dep[-2]>worst[w]: worst[w]=dep[-2]; arg[w]=(b.round(3),c.round(3))
    print(l,'robust second component depth  dK∩L: %.4f   dK\\L: %.4f'%tuple(max(x,0) for x in worst),arg,flush=True)
