import numpy as np, sys
from scipy.spatial import ConvexHull
from scipy.optimize import minimize
def fibo(n):
    i=np.arange(n)+.5; z=1-i/n; ph=i*np.pi*(1+5**.5); s=np.sqrt(1-z*z)
    return np.stack([s*np.cos(ph),s*np.sin(ph),z],-1)
U0=fibo(400)
def L(P,edges,wts,U): # perimeter = sum_e len_e * [normal cone arc functional] -> via planar hull instead
    pass
def per(P,u):
    a=np.cross(u,[1,0,0] if abs(u[0])<.7 else [0,1,0]); a/=np.linalg.norm(a); b=np.cross(u,a)
    Q=np.stack([P@a,P@b],1); return ConvexHull(Q).area
TH=np.linspace(0,2*np.pi,720,endpoint=False); 
def perall(P,U):
    # perimeter as integral of support, vectorised
    a=np.cross(U,[1,0,0]); bad=np.linalg.norm(a,axis=1)<.3; a[bad]=np.cross(U[bad],[0,1,0]); a/=np.linalg.norm(a,axis=1)[:,None]; b=np.cross(U,a)
    th=TH[::12]; D=a[:,None,:]*np.cos(th)[None,:,None]+b[:,None,:]*np.sin(th)[None,:,None]
    return (D@P.T).max(-1).mean(1)*2*np.pi
def val(P,full=False):
    H=ConvexHull(P); S=H.area
    E=[];ps=P[H.vertices]
    for i in range(len(ps)):
        for j in range(i): E.append((ps[i]-ps[j])/np.linalg.norm(ps[i]-ps[j]))
    UU=np.concatenate([U0,np.array(E)])
    l=perall(P,UU); best=9e9; bu=None
    for k in np.argsort(l)[:4]:
        u=UU[k]; best=min(best,per(P,u))
        a=np.cross(u,[1,0,0] if abs(u[0])<.7 else [0,1,0]); a/=np.linalg.norm(a); b=np.cross(u,a)
        f=lambda x:per(P,(u+x[0]*a+x[1]*b)/np.linalg.norm(u+x[0]*a+x[1]*b))
        o=minimize(f,[0,0],method='Nelder-Mead',options=dict(xatol=1e-4,fatol=1e-6,maxiter=90,initial_simplex=[[0,0],[.06,0],[0,.06]]))
        if o.fun<best: best=o.fun
    return best**2/S
if __name__=='__main__':
    T=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1.]]); print('tet',val(T))
    for n in map(int,sys.argv[1:]):
        for s in range(3):
            r=np.random.default_rng(s); P=r.normal(size=(n,3)); P/=np.linalg.norm(P,axis=1)[:,None]; v=val(P); st=.2; stall=0
            for it in range(1500):
                Q=P+st*r.normal(size=P.shape)*(r.random((n,1))<.5); 
                try: w=val(Q)
                except Exception: continue
                if w>v: P,v=Q/np.linalg.norm(Q-Q.mean(0),axis=1).max(),w; st*=1.3
                else: st*=.97
                if st<1e-4: st=.05; stall+=1
                if stall>3: break
            print(n,s,v,it,flush=True)
            np.save(f'a10_{n}_{s}.npy',P)
