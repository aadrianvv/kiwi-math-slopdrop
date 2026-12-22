from slp import *
def auer(P,mode):
    V,E=P; best=(-1,)
    X=V if mode else E
    for i in range(len(X)):
        for j in range(i):
            d=abs(np.linalg.det(np.array([X[i],X[j]])))
            if d>best[0]: best=(d,i,j)
    _,i,j=best
    M=np.array([X[i],X[j]]).T if mode else np.linalg.inv(np.array([X[i],X[j]]))
    # new coords: v = M c
    Mi=np.linalg.inv(M); return V@Mi.T, E@M
PR=[(0,1),(1,2),(0,2)]
def setup(three):
    V3=[];E3=[]
    for (i,j),(V,E) in zip(PR,three):
        a=np.zeros((len(V),3));a[:,i]=V[:,0];a[:,j]=V[:,1];V3.append(a)
        a=np.zeros((len(E),3));a[:,i]=E[:,0];a[:,j]=E[:,1];E3.append(a)
    V3=np.vstack(V3);E3=np.vstack(E3); return np.vstack([V3,-V3]),E3
def mer(A,V3,E3,P4):
    V,E=P4; t=max(1,np.abs(E3@A@V.T).max())
    n=np.cross(A[:,0],A[:,1]);n/=np.linalg.norm(n);Pi=A@np.linalg.inv(A.T@A);Fs=[]
    b=V3@n
    for e in E:
        F0=Pi@e;a=V3@F0;s=minmax(a,b);Fs.append(F0+s*n);t=max(t,(a+s*b).max())
    return t,Fs
def solve4(V3,E3,P4,A,iters=100,r=.2):
    V,E=P4;m=len(E);nv=6+3*m+1
    t,Fs=mer(A,V3,E3,P4)
    for it in range(iters):
        if t<1+1e-7: break
        rows=[];b=[]
        G=np.einsum('ka,pb->kpab',E3,V).reshape(-1,6); v=(E3@A@V.T).reshape(-1)
        R=np.zeros((len(G),nv));R[:,:6]=G;R[:,-1]=-1;R2=np.zeros_like(R);R2[:,:6]=-G;R2[:,-1]=-1
        rows+=[R,R2];b+=[-v,v];Aeq=[];
        for f,F in enumerate(Fs):
            R=np.zeros((len(V3),nv));R[:,6+3*f:9+3*f]=V3;R[:,-1]=-1;rows.append(R);b.append(-V3@F)
            for a in range(2):
                q=np.zeros(nv);q[6+3*f:9+3*f]=A[:,a];q[a:6:2]=F;Aeq.append(q)
        rows=np.vstack(rows);b=np.concatenate(b);c=np.zeros(nv);c[-1]=1
        ok=False
        while r>1e-9:
            s=linprog(c,rows,b,np.array(Aeq),np.zeros(2*m),bounds=[(-r,r)]*6+[(-20*r,20*r)]*(3*m)+[(1,None)],method='highs')
            if s.status!=0: r/=3;continue
            pred=t-s.fun
            if pred<1e-10: return t,A
            A2=A+s.x[:6].reshape(3,2);t2,F2=mer(A2,V3,E3,P4)
            if t2<t-.1*pred:
                if t2<t-.6*pred:r=min(1,2*r)
                A,t,Fs=A2,t2,F2;ok=True;break
            r/=3
        if not ok:break
    return t,A
def sand(three,P4,rng,starts=10):
    V3,E3=setup(three);b=(9,);cnt=0
    for s in range(starts):
        x=solve4(V3,E3,P4,rng.normal(size=(3,2))*.8)
        if x[0]<b[0]:b=x
        cnt+= x[0]<1+1e-6
    return b,cnt
if __name__=="__main__":
    import sys
    rng=np.random.default_rng(int(sys.argv[1]))
    for tr in range(int(sys.argv[2])):
        q=[randpoly(rng.integers(2,7),rng) for _ in range(4)]
        out=[]
        for md in range(3):
            th=[auer(p,rng.integers(0,2)) for p in q[:3]]
            th=[(V[:,::-1],E[:,::-1]) if rng.random()<.5 else (V,E) for V,E in th]
            x,c=sand(th,q[3],rng,8); out.append((round(float(x[0]),4),c))
        print([len(p[0]) for p in q],out,flush=True)
