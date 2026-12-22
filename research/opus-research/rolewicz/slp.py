import numpy as np
from scipy.optimize import linprog
# polygon given by vertices of half (one per antipodal pair), ccw order over angle pi
def poly(V):
    V=np.array(V,float); a=np.arctan2(V[:,1],V[:,0])%np.pi
    V=np.where((np.arctan2(V[:,1],V[:,0])<0)[:,None]|(np.arctan2(V[:,1],V[:,0])>=np.pi-1e-15)[:,None],-V,V)
    V=V[np.argsort(np.arctan2(V[:,1],V[:,0]))]
    n=len(V); E=[]
    for k in range(n):
        p=V[k]; q=V[k+1] if k<n-1 else -V[0]
        E.append(np.linalg.solve(np.array([p,q]),[1,1]))
    return V,np.array(E)
def regular(m,ph=0): # 2m-gon
    return poly([[np.cos(ph+np.pi*k/m),np.sin(ph+np.pi*k/m)] for k in range(m)])
def randpoly(m,rng):
    while 1:
        th=np.sort(rng.uniform(0,np.pi,m)); r=rng.uniform(.5,1,m)
        V=np.c_[r*np.cos(th),r*np.sin(th)]
        P,E=poly(V)
        if (np.abs(P@E.T)<=1+1e-9).all() :
            # corners nondegenerate
            return P,E
def merit(W,polys,want=False):
    # W list of 3x2
    pts=[ (W[j]@polys[j][0].T).T for j in range(len(W))]
    t=0;Fs=[]
    for i,(V,E) in enumerate(polys):
        n=np.cross(W[i][:,0],W[i][:,1]); nn=np.linalg.norm(n); n=n/nn
        Pi=W[i]@np.linalg.inv(W[i].T@W[i])
        oth=np.vstack([pts[j] for j in range(len(W)) if j!=i])
        oth=np.vstack([oth,-oth])
        b=oth@n
        for e in E:
            F0=Pi@e; a=oth@F0
            # min_s max(a+s b): convex pw linear; ternary via bracket
            s=minmax(a,b)
            F=F0+s*n; Fs.append(F); t=max(t,(a+s*b).max(),1.0)
    return (t,Fs) if want else t
def minmax(a,b):
    # symmetric family => max is >=|.|; walk along
    s=0.
    for _ in range(200):
        v=a+s*b; m=v.max(); act=v>=m-1e-12*(1+abs(m))
        bp=b[act].max(); bm=b[act].min()
        if bp>=0 and bm<=0: return s
        if bm>0: # decrease s
            k=np.where(act)[0][np.argmin(b[act])]; 
            c=(b<b[k]-1e-14); d=(v[k]-v[c])/(b[k]-b[c]); st=d.min(); s-=max(st,1e-15)
        else:
            k=np.where(act)[0][np.argmax(b[act])]
            c=(b>b[k]+1e-14); d=(v[k]-v[c])/(b[c]-b[k]); st=d.min(); s+=max(st,1e-15)
    return s
def solve(polys,rng,iters=150,W=None,tol=1e-7,verbose=False):
    N=len(polys)
    if W is None:
        W=[np.linalg.qr(rng.normal(size=(3,3)))[0][:,:2]@(np.eye(2)+.3*rng.normal(size=(2,2))) for _ in range(N)]
    t,Fs=merit(W,polys,True); r=.2
    ne=[len(p[1]) for p in polys]; Et=sum(ne); nv=6*N+3*Et+1
    ow=[i for i in range(N) for _ in range(ne[i])]
    for it in range(iters):
        if t<=1+tol: break
        A=[];b=[];Aeq=[];beq=[]
        for f,(F,i) in enumerate(zip(Fs,ow)):
            c=6*N+3*f
            for j in range(N):
                V=polys[j][0]; P=V@W[j].T
                if j==i:
                    for a in range(2):
                        row=np.zeros(nv); row[c:c+3]=W[i][:,a]; row[6*i+a::2][:3]=F; Aeq.append(row); beq.append(0)
                    continue
                m=len(V); R=np.zeros((m,nv)); R[:,c:c+3]=P
                R[:,6*j:6*j+6]=np.einsum('a,kb->kab',F,V).reshape(m,6)
                v=P@F
                R1=R.copy();R1[:,-1]=-1; R2=-R;R2[:,-1]=-1
                A+= [R1,R2]; b+=[-v,v]
        A=np.vstack(A);b=np.concatenate(b)
        cst=np.zeros(nv);cst[-1]=1
        while r>1e-9:
            bd=[(-r,r)]*(6*N)+[(-10*r,10*r)]*(3*Et)+[(1,None)]
            s=linprog(cst,A,b,np.array(Aeq),beq,bounds=bd,method='highs')
            if s.status!=0: r/=3; continue
            W2=[W[j]+s.x[6*j:6*j+6].reshape(3,2) for j in range(N)]
            t2,F2=merit(W2,polys,True)
            pred=t-s.fun
            if pred<1e-10: return t,W,Fs
            if t2<t-.1*pred:
                if t2<t-.6*pred: r=min(1,r*2)
                W,t,Fs=W2,t2,F2; break
            r/=3
        else: break
        if verbose: print(it,t,r)
    return t,W,Fs
def best(polys,rng,starts=20,**k):
    B=(9,)
    for s in range(starts):
        x=solve(polys,rng,**k)
        if x[0]<B[0]-1e-9: B=x
        if B[0]<1+1e-6: break
    return B[0],s+1,B
if __name__=="__main__":
    import sys,time
    rng=np.random.default_rng(int(sys.argv[1]))
    S=regular(2);H=regular(3);O=regular(4);C=regular(8)
    for name,q in dict(SHO=[S,H,O],SHOC=[S,H,O,C],SSSH=[S,S,S,H],HHHS=[H,H,H,S],CCCS=[C,C,C,S],SSSC=[S,S,S,C],HHSS=[H,H,S,S],CCSS=[C,C,S,S],HHCC=[H,H,C,C],HHHC=[H,H,H,C],SSSS=[S]*4,HHHH=[H]*4).items():
        t0=time.time(); x=best(q,rng,starts=15); print(name,x[0],x[1],round(time.time()-t0,1),flush=True)
