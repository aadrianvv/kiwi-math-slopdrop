import maxd
from maxd import *
import inspect
src=inspect.getsource(run2).replace("def run2(P,rng,w=None,iters=300,r=.1):","def run3(P,rng,AQ,iters=300,r=.05):\n    w=None").replace("    A=[np.linalg.qr(rng.normal(size=(3,2)))[0]@(np.eye(2)+.3*rng.normal(size=(2,2))) for _ in P]\n    Q=[np.linalg.inv(a.T@a)@a.T for a in A]\n","    A,Q=AQ\n")
exec(src)
def contacts(A,Q,P,tol=1e-6):
    N=len(P);c=[]
    for i in range(N):
        for j in range(N):
            m=P[j][1]@Q[j]@A[i]@P[i][0].T
            for e,v in zip(*np.where(np.abs(m)>1-tol)): c.append((i,j,v,e))
    return c
rng=np.random.default_rng(2);t0=time.time()
while time.time()-t0<240:
    q=[randpoly(rng.integers(3,7),rng) for _ in range(4)]
    f,A,Q=run2(q,rng)
    if f<-1e-4:
        h=[f]
        for k in range(8):
            f2,A2,Q2=run3(q,rng,([a+.01*rng.normal(size=(3,2)) for a in A],[a+.01*rng.normal(size=(2,3)) for a in Q]))
            if f2>f: f,A,Q=f2,A2,Q2
            h.append(f2)
        print([len(p[0]) for p in q],np.round(h,5),'norms/dets',[round(float(np.linalg.det(Q[i]@A[i])),4) for i in range(4)],len(contacts(A,Q,q)),flush=True)
        if f<-1e-4: print('   ',contacts(A,Q,q))
