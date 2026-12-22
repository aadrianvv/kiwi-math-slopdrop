"""Floating-point attack on Lemma 1 (not a proof).  For each body prints
Q = [S(K)/L_K^d] / [S(B)/L_B^d] = (E vol simplex / sqrt(det Cov)) / (same for the ball).
Lemma 1 says Q <= 1.  Bodies are chosen to be hard or degenerate.  python lemma1_mc.py"""
import numpy as np, math
rng=np.random.default_rng(20261222)
def ball(n,d):
    x=rng.standard_normal((n,d)); x/=np.linalg.norm(x,axis=1)[:,None]
    return x*rng.random(n)[:,None]**(1/d)
def simp(n,d):
    e=rng.exponential(size=(n,d+1)); return (e/e.sum(1)[:,None])[:,:d]
def cone(n,base,d):          # cone over (d-1)-dim body
    h=rng.random(n)**(1/d); return np.c_[base*h[:,None],h]
def flip(x): x=x.copy(); x[:,-1]=(1-x[:,-1])*rng.choice([-1,1],len(x)); return x
def rej(ind,n,d):
    out=[];c=0
    while c<n:
        x=rng.uniform(-1,1,(n,d)); x=x[ind(x)]; out.append(x); c+=len(x)
    return np.concatenate(out)[:n]
def SBall(d):
    m=d+1; B=lambda x,y: math.gamma(x+1)/math.gamma(y+1)/math.gamma(x-y+1)
    s=B(m,m/2)**m/B(m*m,m*m/2)/2**d
    vol=math.pi**(d/2)/math.gamma(d/2+1); return s*vol*(d+2)**(d/2)   # E vol / sqrt det Cov
def Q(gen,d,N=1500000):
    y=[gen(N) for _ in range(d+1)]
    v=abs(np.linalg.det(np.stack([y[i]-y[0] for i in range(1,d+1)],1)))/math.factorial(d)
    sd=math.sqrt(np.linalg.det(np.atleast_2d(np.cov(np.concatenate(y).T))))
    return v.mean()/sd/SBall(d), v.std()/math.sqrt(N)/sd/SBall(d)
u=lambda n:2*rng.random(n)-1
def sph(n,p,q,k):   # {|x_perp|^2k + |z|^(2q) <=1}
    return rej(lambda x:(x[:,0]**2+x[:,1]**2)**p+abs(x[:,2])**q<=1,n,3)
B3={
 'ball':lambda n:ball(n,3),'tetrahedron':lambda n:simp(n,3),'cube':lambda n:rng.random((n,3)),
 'cylinder':lambda n:np.c_[ball(n,2),u(n)],'cone':lambda n:cone(n,ball(n,2),3),
 'double cone':lambda n:flip(cone(n,ball(n,2),3)),'octahedron':lambda n:flip(cone(n,np.stack([u(n),u(n)],1),3)),
 'tri. bipyramid':lambda n:flip(cone(n,simp(n,2)-1/3,3)),
 'half ball':lambda n:np.c_[(b:=ball(n,3))[:,:2],abs(b[:,2])],
 'near-ellipsoid |x|^2+|z|^2.2':lambda n:sph(n,1,2.2,0),'near-ellipsoid |x|^2+|z|^1.8':lambda n:sph(n,1,1.8,0),
 'truncated ball |z|<.9':lambda n:rej(lambda x:((x**2).sum(1)<=1)&(abs(x[:,2])<=.9),n,3),
 'needle cap (ball cap z>.9)':lambda n:rej(lambda x:(x[:,0]**2+x[:,1]**2)*.19+(.95+.05*x[:,2])**2<=1,n,3),
 'conv(ball, far point 5)':lambda n:rej(lambda x:np.where(5*(x[:,2]+1)/2*0+(3*x[:,2]+2)<=.2,((x[:,0]**2+x[:,1]**2)+(3*x[:,2]+2)**2<=1),np.hypot(x[:,0],x[:,1])<=(5-(3*x[:,2]+2))/math.sqrt(24)),n,3),
}
if __name__=='__main__':
    for k,g in B3.items(): q,e=Q(g,3); print(f"d=3 {k:34s} Q={q:.5f} +- {e:.5f}")
    for d in (1,2,4,6):
        for k,g in {'ball':lambda n:ball(n,d),'simplex':lambda n:simp(n,d),'cube':lambda n:rng.random((n,d))}.items():
            q,e=Q(g,d,400000); print(f"d={d} {k:34s} Q={q:.5f} +- {e:.5f}")
