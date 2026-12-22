from rs import *
def phi(P,th,t):
    V,E=P; p,q=qof(E,th,t); T=.5*(p[0]*q[1]-p[1]*q[0])
    VV=np.vstack([V,-V]); VV=VV[np.argsort(np.arctan2(VV[:,1],VV[:,0]))]
    a0=np.arctan2(p[1],p[0]); rel=(np.arctan2(VV[:,1],VV[:,0])-a0)%(2*np.pi)
    al=(np.arctan2(q[1],q[0])-a0)%(2*np.pi)
    idx=np.argsort(rel); pts=[p]+[VV[i] for i in idx if 0<rel[i]<al]+[q]
    s=sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(pts,pts[1:]))/2
    return s+T
def argmax(P,t,n=180):
    g=np.linspace(0,np.pi,n+1); v=[phi(P,x,t) for x in g]
    best=(-1,)
    for k in np.argsort(v)[::-1][:6]:
        lo,hi=g[k]-np.pi/n,g[k]+np.pi/n
        for _ in range(45):
            m1=lo+.382*(hi-lo);m2=lo+.618*(hi-lo)
            if phi(P,m1,t)<phi(P,m2,t): lo=m1
            else: hi=m2
        x=(lo+hi)/2;f=phi(P,x,t)
        if f>best[0]: best=(f,x)
    return best[1]
def rounded(rng,m,k,eps):
    # smooth-ish polygon: perturb regular 2m-gon by many cuts
    th=np.sort(rng.uniform(0,np.pi,k)); 
    base=regular(m)[1]
    E=[]
    for x in th:
        u=np.array([np.cos(x),np.sin(x)]); h=max(abs(regular(m)[0]@u)); E.append(u/(h*(1-eps*rng.random())))
    E=np.array(E); W,_=poly_from_edges(np.vstack([E,base]))
    return W
def poly_from_edges(E):
    from scipy.spatial import ConvexHull
    A=np.vstack([E,-E]); h=ConvexHull(A); D=A[h.vertices]; # dual hull; vertices of primal= edges of dual
    V=[]
    for i in range(len(D)):
        a,b=D[i],D[(i+1)%len(D)]; V.append(np.linalg.solve(np.array([a,b]),[1,1]))
    V=np.array(V); V=V[np.arctan2(V[:,1],V[:,0])%(2*np.pi)<np.pi-1e-12]
    return poly(V),None
if __name__=="__main__":
    rng=np.random.default_rng(int(sys.argv[1]));t=float(sys.argv[2]);t0=time.time();R=[]
    while time.time()-t0<100:
        k=rng.integers(3)
        P=randpoly(rng.integers(2,8),rng) if k==0 else rounded(rng,rng.integers(2,5),rng.integers(4,14),rng.choice([.3,.1,.02]))
        th=argmax(P,t); d=dat(P[1],th,t); R.append((round(float(min(d[0],d[1])),3),round(float(max(d[0],d[1])),3),round(float(d[2]),3),k,len(P[0])))
    R.sort(); print(len(R),R[:12]); R.sort(key=lambda x:x[0]+x[1]); print(R[:12]); R.sort(key=lambda x:1/max(x[0],1e-9)+1/max(x[1],1e-9)); print(R[-6:])
