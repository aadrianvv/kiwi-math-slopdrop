import numpy as np, itertools, sys
from scipy.spatial import ConvexHull
def data(V):
    """V: vertices (symmetric). returns vol, A(K)=sum_F |F| nn^T/h, polar vertices"""
    h=ConvexHull(V); eq=h.equations; n=V.shape[1]
    vol=h.volume
    y=eq[:,:-1]/(-eq[:,-1:])   # polar vertex per simplex facet
    # cone volume of simplex = |F| h/n ;  A = sum |F|/h nn^T = sum |F| h * y y^T
    cv=np.abs(np.linalg.det(V[h.simplices]))/F(n)
    A=n*np.einsum('i,ij,ik->jk',cv,y,y)
    return vol,A,y
from math import factorial as F
def J(V):
    V=np.vstack([V,-V]); a,A,y=data(V); y=np.unique(np.round(y,10),axis=0); b,B,_=data(y)
    return a*b, np.trace(A@B)
def T(V):
    P,t=J(V); return (P+t)/10
if __name__=="__main__":
    print("cube val",64/6)
    I=np.eye(3)
    cube=np.array([[1,a,b] for a in(1,-1) for b in(1,-1)],float)
    hexag=np.array([[np.cos(t),np.sin(t)] for t in np.arange(3)*np.pi/3])
    g=(1+5**.5)/2
    ex={'cube':cube,'oct':I,'hexprism':np.array([[*p,s] for p in hexag for s in(1,-1)]),
    'hexbipyr':np.vstack([np.c_[hexag,np.zeros(3)],[0,0,1]]),
    'cuboct':np.array([[1,1,0],[1,-1,0],[1,0,1],[1,0,-1],[0,1,1],[0,1,-1]],float),
    'icos':np.array([[0,1,g],[0,1,-g],[1,g,0],[1,-g,0],[g,0,1],[-g,0,1]]),
    'octaprism':np.array([[np.cos(t),np.sin(t),s] for t in np.arange(4)*np.pi/4 for s in(1,-1)])}
    for k,V in ex.items():
        P,t=J(V); print(k,"P",P,"tr",t,"Kd",(P+t)/10)
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
    best=0
    for m in range(4,12):
        r=[T(rng.normal(size=(m,3))) for _ in range(300)]
        print(m,max(r),min(r))
    # hill climb
    for m in (4,5,6,7,8,10):
        for tr in range(4):
            V=rng.normal(size=(m,3)); V/=np.linalg.norm(V,axis=1)[:,None]; f=T(V); s=.3
            for it in range(3000):
                W=V+s*rng.normal(size=V.shape)*(rng.random((m,1))<.4)
                try: g_=T(W)
                except Exception: continue
                if g_>f: V,f=W,g_; s*=1.2
                else: s*=.985
                if s<1e-7: break
            print("climb",m,f,"P=",J(V)[0])
