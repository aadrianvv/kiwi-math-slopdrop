from slp import *
import sys,time
def val(A,Q,P):
    return max([np.abs(P[j][1]@Q[j]@A[i]@P[i][0].T).max() for i in range(len(P)) for j in range(len(P)) if i!=j]+[1])
def fixQ(A,Q):  # renormalise: Q_i A_i = I
    return [np.linalg.solve(q@a,q) for a,q in zip(A,Q)]
def run(P,rng,iters=200,r=.2):
    N=len(P);A=[np.linalg.qr(rng.normal(size=(3,2)))[0]@(np.eye(2)+.3*rng.normal(size=(2,2))) for _ in P]
    Q=[np.linalg.inv(a.T@a)@a.T for a in A]
    t=val(A,Q,P)
    for it in range(iters):
        if t<1+1e-7:break
        R=[];b=[];Re=[];nv=12*N+1
        for i in range(N):
            for j in range(N):
                E=P[j][1];V=P[i][0]
                if i==j:
                    E=np.eye(2);V=np.eye(2)
                g=np.zeros((len(E)*len(V),nv))
                X=E@Q[j] ; Y=A[i]@V.T
                g[:,6*i:6*i+6]=np.einsum('ea,vb->evab',X,V).reshape(-1,6)
                g[:,6*N+6*j:6*N+6*j+6]=np.einsum('eb,av->evba',E,Y).reshape(-1,6)
                v=(X@Y).reshape(-1)
                if i==j: Re.append(g)
                else:
                    g1=g.copy();g1[:,-1]=-1;g2=-g;g2[:,-1]=-1;R+=[g1,g2];b+=[-v,v]
        R=np.vstack(R);b=np.concatenate(b);Re=np.vstack(Re);c=np.zeros(nv);c[-1]=1;ok=False
        while r>1e-9:
            s=linprog(c,R,b,Re,np.zeros(len(Re)),bounds=[(-r,r)]*(12*N)+[(1,None)],method='highs')
            if s.status!=0:r/=3;continue
            pred=t-s.fun
            if pred<1e-10:return t,A,Q
            A2=[A[i]+s.x[6*i:6*i+6].reshape(3,2) for i in range(N)];Q2=fixQ(A2,[Q[i]+s.x[6*N+6*i:6*N+6*i+6].reshape(2,3) for i in range(N)])
            t2=val(A2,Q2,P)
            if t2<t-.1*pred:
                if t2<t-.6*pred:r=min(1,2*r)
                A,Q,t=A2,Q2,t2;ok=True;break
            r/=3
        if not ok:break
    return t,A,Q
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]));N=int(sys.argv[2]);t0=time.time()
    S=regular(2);H=regular(3);O=regular(4);C=regular(8)
    cases=[[S,H,O,C][:N],[S,S,H,H][:N],[S,C,C,C][:N]]+[[randpoly(rng.integers(2,6),rng) for _ in range(N)] for _ in range(60)]
    for q in cases:
        r=[]
        for s in range(12):
            r.append(round(float(run(q,rng)[0]),5))
            if r[-1]<1+1e-5:break
        print([len(p[0]) for p in q],min(r),len(r),flush=True)
        if time.time()-t0>200:break
