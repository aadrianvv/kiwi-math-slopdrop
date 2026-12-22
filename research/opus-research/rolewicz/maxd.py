from proj import *
def run2(P,rng,w=None,iters=300,r=.1):
    N=len(P); w=np.ones(N) if w is None else w
    A=[np.linalg.qr(rng.normal(size=(3,2)))[0]@(np.eye(2)+.3*rng.normal(size=(2,2))) for _ in P]
    Q=[np.linalg.inv(a.T@a)@a.T for a in A]
    def nm(A,Q): return np.array([[np.abs(P[j][1]@Q[j]@A[i]@P[i][0].T).max() for j in range(N)] for i in range(N)])
    def norma(A,Q):
        t=nm(A,Q).max(); return [a/t for a in A],Q
    def phi(A,Q): return sum(w[i]*np.log(abs(np.linalg.det(Q[i]@A[i]))) for i in range(N))
    A,Q=norma(A,Q);f=phi(A,Q);nv=12*N
    for it in range(iters):
        R=[];b=[];c=np.zeros(nv)
        for i in range(N):
            Ti=np.linalg.inv(Q[i]@A[i])
            c[6*i:6*i+6]-=w[i]*(Ti@Q[i]).T.reshape(-1); c[6*N+6*i:6*N+6*i+6]-=w[i]*(A[i]@Ti).T.reshape(-1)
            for j in range(N):
                E=P[j][1];V=P[i][0]
                g=np.zeros((len(E)*len(V),nv));X=E@Q[j];Y=A[i]@V.T
                g[:,6*i:6*i+6]=np.einsum('ea,vb->evab',X,V).reshape(-1,6)
                g[:,6*N+6*j:6*N+6*j+6]=np.einsum('eb,av->evba',E,Y).reshape(-1,6)
                v=(X@Y).reshape(-1);R+=[g,-g];b+=[1-v,1+v]
        s=linprog(c,np.vstack(R),np.concatenate(b),bounds=[(-r,r)]*nv,method='highs')
        if s.status!=0: r/=2;continue
        pred=-s.fun
        if pred<1e-9:break
        A2=[A[i]+s.x[6*i:6*i+6].reshape(3,2) for i in range(N)];Q2=[Q[i]+s.x[6*N+6*i:6*N+6*i+6].reshape(2,3) for i in range(N)]
        A2,Q2=norma(A2,Q2);f2=phi(A2,Q2)
        if f2>f+.1*pred: A,Q,f=A2,Q2,f2; r=min(.5,r*2)
        else:
            r/=3
            if r<1e-7:break
    return f,A,Q
if __name__=="__main__":
    rng=np.random.default_rng(2);t0=time.time()
    S=regular(2);H=regular(3);O=regular(4)
    for q in [[S,H,O,H],[S,S,H,H]]+[[randpoly(rng.integers(2,5),rng) for _ in range(4)] for _ in range(30)]:
        print([len(p[0]) for p in q],[round(float(run2(q,rng)[0]),4) for _ in range(6)],flush=True)
        if time.time()-t0>200:break
