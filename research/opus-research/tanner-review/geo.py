# referee's own closed-form s(P)=area(P n S^2), v(P)=vol(P n B) for tetrahedra (vectorised), any position of 0
import numpy as np
PI=np.pi
def anti(psi,th,b):
    """odd antiderivatives in psi of the ray contributions (area with R>=1, int min(R,1)^3/3);
       th=tan h>=0, plane distance b>0"""
    a=np.abs(psi); sg=np.sign(psi); ch=1/np.sqrt(1+th*th)
    bb=np.minimum(b,1.0); rho=np.sqrt(1-bb*bb)
    x=np.clip(th*bb/np.where(rho>0,rho,1),0,None); x=np.where(rho>0,x,2.0)
    pc=np.where(x<1,np.arccos(np.minimum(x,1)),0.0)
    m=np.minimum(a,pc); o=a-m
    asn=lambda t:np.arcsin(np.clip(np.sin(t)*ch,-1,1))
    S=bb*o-(asn(a)-asn(m))
    V=bb**3/6*th**2*np.tan(m)+bb*rho**2/6*o+S/3
    return sg*S,sg*V
def sv(P):
    """P: (N,4,3) vertices"""
    P=np.asarray(P,float); N=P.shape[0]; S=np.zeros(N);V=np.zeros(N); cen=P.mean(1)
    for i in range(4):
        idx=[j for j in range(4) if j!=i]; A,B,C=(P[:,j] for j in idx)
        n=np.cross(B-A,C-A); n/=np.linalg.norm(n,axis=1)[:,None]
        fl=np.einsum('ij,ij->i',n,A-P[:,i])<0; n[fl]*=-1        # outer normal
        d=np.einsum('ij,ij->i',n,A); sgn=np.sign(d); b=np.abs(d)+1e-300
        foot=n*d[:,None]; T=[A-foot,B-foot,C-foot]; tc=sum(T)/3
        for k in range(3):
            p,q=T[k],T[(k+1)%3]; e=q-p; L=np.linalg.norm(e,axis=1)[:,None]; e=e/L
            t1=np.einsum('ij,ij->i',p,e); t2=np.einsum('ij,ij->i',q,e); f=p-t1[:,None]*e
            dist=np.linalg.norm(f,axis=1)+1e-300
            side=np.sign(np.einsum('ij,ij->i',f,f-tc))            # + if foot on inner side of the edge
            s1,v1=anti(np.arctan2(t1,dist),dist/b,b); s2,v2=anti(np.arctan2(t2,dist),dist/b,b)
            S+=sgn*side*(s2-s1); V+=sgn*side*(v2-v1)
    return S,V
REG=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/np.sqrt(3)
def reg(b):
    b=np.atleast_1d(b); return sv(REG[None]*3*b[:,None,None])
_b=np.linspace(1e-3,1.0,40001); _s,_v=reg(_b)
def sreg_of_v(v,it=60):
    lo=np.zeros_like(v)+1e-6; hi=np.ones_like(v)
    for _ in range(it):
        m=(lo+hi)/2; up=reg(m)[1]<v; lo=np.where(up,m,lo); hi=np.where(up,hi,m)
    return reg((lo+hi)/2)[0],(lo+hi)/2
if __name__=="__main__":
    rng=np.random.default_rng(1)
    X=rng.normal(size=(400000,3)); X/=np.linalg.norm(X,axis=1)[:,None]; R=rng.random(400000)**(1/3)
    def ins(P,Y):
        M=np.linalg.inv((P[1:]-P[0]).T); c=(Y-P[0])@M.T; return (c>=0).all(1)&(c.sum(1)<=1)
    w=0
    for i in range(60):
        P=rng.normal(size=(4,3))*rng.choice([.7,1,2])+rng.normal(size=3)*rng.choice([0,.5])
        s,v=sv(P[None]); ms=ins(P,X).mean()*4*PI; mv=ins(P,X*R[:,None]).mean()*4*PI/3
        w=max(w,abs(ms-s[0])/.01,abs(mv-v[0])/.0034)
        if i<5: print(s[0],ms,v[0],mv, "0 inside" if ins(P,np.zeros((1,3)))[0] else "")
    print("worst dev /sigma",w)
    print(reg(np.array([1/3]))[1],8*3**.5/27, reg(np.array([1/3**.5,.45])))
