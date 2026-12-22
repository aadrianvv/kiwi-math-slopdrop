# d=2: (i) sample triples in polygon K, exterior centre, estimate M(s)/(s^{2.5}); rare-event sampling:
# choose z,r,u by (1.4) density: instead draw exterior balls and compute the measure by integrating.
# M(s)=int_{z notin K} int_r 1[s/2<V<=s] 2 r^3 * I(z,r) , I = int over arcs (inside K) of area(u0,u1,u2)
import numpy as np, math
rng=np.random.default_rng(3)
polys={'square':np.array([[0,0],[1,0],[1,1],[0,1.]]),'sliver triangle':np.array([[0,0],[10,0],[0,.2]]),'triangle':np.array([[0,0],[1.5,0],[0,4/3]])}
def shoelace(P): x,y=P.T; return .5*abs(x@np.roll(y,-1)-y@np.roll(x,-1))
for name,P in polys.items():
    P=P/math.sqrt(shoelace(P)); c=P.mean(0)
    E=np.roll(P,-1,0)-P; N=np.c_[E[:,1],-E[:,0]]; L=np.linalg.norm(E,axis=1); N/=L[:,None]; b=(N*P).sum(1)
    Dm=max(np.linalg.norm(p-q) for p in P for q in P)
    res={}
    m=120000
    # param: p on boundary (edge: u=normal; vertex: u in cone); t log-uniform; h=r-t log-uniform. dz=dlen dt (edge) or t dt dtheta (vertex)
    lt=(math.log(1e-5),math.log(1e5)); lh=(math.log(1e-9),math.log(3*Dm))
    A=np.zeros(m);W=np.zeros(m)
    ang=np.arctan2(N[:,1],N[:,0]); per=L.sum()
    for q in range(m):
        t=math.exp(rng.uniform(*lt));h=math.exp(rng.uniform(*lh)); w=t*(lt[1]-lt[0])*h*(lh[1]-lh[0])
        if rng.random()<.5:
            i=rng.choice(len(L),p=L/per); s=rng.random(); p=P[i]+s*E[i];u=N[i];w*=2*per
        else:
            i=rng.integers(len(L)); a0=ang[i-1];da=(ang[i]-a0)%(2*math.pi); th=a0+rng.random()*da;p=P[i];u=np.array([math.cos(th),math.sin(th)]); w*=2*len(L)*da*t
        r=t+h; H=h*(2*t+h)
        # area of K∩B by polar rays from p (vectorised)
        # rays: finer near directions; stratify
        k=400; g=(np.arange(k)+.5)/k*2*math.pi; 
        # use angular substitution concentrated near boundary tangent when flat
        base=math.atan2(-u[1],-u[0]); x=(np.arange(k)+.5)/k*2-1; g=base+np.sign(x)*(math.pi/2)*(1-(1-abs(x))**4); jac=(math.pi/2)*4*(1-abs(x))**3*(2/k)
        e=np.c_[np.cos(g),np.sin(g)]; sp=e@N.T; sl=np.maximum(b-N@p,0); sl[sl<1e-12]=0
        with np.errstate(all='ignore'):
            ex=np.where(sp>1e-14,sl/np.where(sp>1e-14,sp,1),np.inf).min(1)
        dl=np.maximum(-(e@u),0); root=H/(t*dl+np.sqrt((t*dl)**2+H)); S=np.minimum(ex,root)
        V=.5*(S*S*jac).sum()
        # arc of circle inside K: rays with root<=ex -> arclength angle about z ; triple integral of area(u) estimated by 1 sample
        on=root<=ex
        if not on.any() or V<=0: continue
        y=p+root[:,None]*e-(p+t*u); al=np.arctan2(y@np.array([-base*0+ -u[1],u[0]]),-(y@u))
        # weights of arcs: d alpha per ray
        dal=np.abs(np.gradient(al))*on; tot=dal.sum()
        if tot<=0: continue
        k3=rng.choice(k,size=(40,3),p=dal/tot); a3=al[k3]
        ar=.5*np.abs(np.sin(a3[:,1]-a3[:,0])+np.sin(a3[:,2]-a3[:,1])+np.sin(a3[:,0]-a3[:,2]))
        # arcs very small: sin sum cancellation -> use product formula
        ar=2*np.abs(np.sin((a3[:,1]-a3[:,0])/2)*np.sin((a3[:,2]-a3[:,1])/2)*np.sin((a3[:,0]-a3[:,2])/2))
        A[q]=V; W[q]=w*2*r**3*tot**3*ar.mean()
    print(name)
    for i in range(2,17,2):
        s=2.**-i; sel=(A>s/2)&(A<=s); M=W[sel].sum()/m; se=math.sqrt((W[sel]**2).sum())/m
        print(f"  s=2^-{i:2d} M/s^2.5={M/s**2.5:9.2f} +- {se/s**2.5:6.2f}   M/(s^2.5(1+log1/s))={M/s**2.5/(1+math.log(1/s)):8.2f}  hits {sel.sum()}")
