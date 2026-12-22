from slp import *
R=[ # for each plane: vertices u,v with v-u also a root ; planes normals (1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)
 ((1,-1,0),(1,0,-1)), ((1,-1,0),(1,0,1)), ((1,1,0),(1,0,-1)), ((1,1,0),(1,0,1))]
R=[np.array(r,float).T for r in R]
def gauge(E,x): return np.abs(E@x).max()
def hexa(V,E,th):
    u=np.array([np.cos(th),np.sin(th)]); u/=gauge(E,u)
    # find v at angle in (0,pi) from u with |v|=1,|v-u|=1
    lo,hi=0.,np.pi
    for _ in range(50):
        m=(lo+hi)/2; v=np.array([np.cos(th+m),np.sin(th+m)]); v/=gauge(E,v)
        if gauge(E,v-u)>1: hi=m
        else: lo=m
    m=lo;v=np.array([np.cos(th+m),np.sin(th+m)]); v/=gauge(E,v)
    return u,v
def place(polys,ths,ors):
    W=[]
    for i,(V,E) in enumerate(polys):
        u,v=hexa(V,E,ths[i])
        T=R[i] if ors[i] else R[i][:,::-1]
        W.append(T@np.linalg.inv(np.c_[u,v]))
    return W
def cub(polys,rng,starts=30,steps=150):
    B=(9,)
    for s in range(starts):
        th=rng.uniform(0,2*np.pi,4);o=rng.integers(0,2,4); t=merit(place(polys,th,o),polys); sg=.5
        for k in range(steps):
            th2=th+sg*rng.normal(size=4)*(rng.random(4)<.6); t2=merit(place(polys,th2,o),polys)
            if t2<t: th,t=th2,t2; sg=min(.7,sg*1.5)
            else: sg*=.93
            if t<1+1e-7 or sg<1e-4: break
        if t<B[0]: B=(t,th,o,s)
        if t<1+1e-6: break
    return B
if __name__=="__main__":
    rng=np.random.default_rng(3)
    S=regular(2);H=regular(3);O=regular(4);C=regular(8)
    for n,q in dict(SSSS=[S]*4,HHHH=[H]*4,CCCC=[C]*4,SHOC=[S,H,O,C],SSSC=[S,S,S,C],SSSH=[S,S,S,H],SCCC=[S,C,C,C],SHHH=[S,H,H,H],SSHH=[S,S,H,H]).items(): print(n,cub(q,rng),flush=True)
    for tr in range(10):
        q=[randpoly(rng.integers(2,6),rng) for _ in range(4)]; print([len(p[0]) for p in q],cub(q,rng),flush=True)
