# independent check, d=3: simplices per point, #exterior-centre simplices / n^{2/3}, and fixed-n vs prediction
import numpy as np, math
from scipy.spatial import Delaunay
rng=np.random.default_rng(7)
C3=24*math.pi**2/35
def box(a):
    a=np.array(a,float)
    return (lambda n: rng.random((n,3))*a, lambda z: ((z>=0)&(z<=a)).all(1))
def ball(n):
    x=rng.normal(size=(n,3)); return x/np.linalg.norm(x,axis=1)[:,None]*rng.random(n)[:,None]**(1/3)
def cyl(n):
    r=np.sqrt(rng.random(n)); t=2*np.pi*rng.random(n); return np.c_[r*np.cos(t),r*np.sin(t),rng.random(n)]
def cone(n):
    h=rng.random(n)**(1/3); r=np.sqrt(rng.random(n))*h; t=2*np.pi*rng.random(n); return np.c_[r*np.cos(t),r*np.sin(t),h]
def tet(n):
    e=rng.exponential(size=(n,4)); return (e/e.sum(1,keepdims=True))[:,:3]
B={'cube':box([1,1,1]),'tetra':(tet,lambda z:(z>=0).all(1)&(z.sum(1)<=1)),
'flat .01':box([1,1,.01]),'needle .01':box([1,.01,.01]),
'cylinder':(cyl,lambda z:(z[:,0]**2+z[:,1]**2<=1)&(z[:,2]>=0)&(z[:,2]<=1)),
'cone':(cone,lambda z:(np.hypot(z[:,0],z[:,1])<=z[:,2])&(z[:,2]<=1)),
'ball':(ball,lambda z:(z**2).sum(1)<=1)}
def centres(P,T):
    a=P[T[:,0]];M=P[T[:,1:]]-a[:,None,:]
    with np.errstate(all='ignore'):
        return a+np.linalg.solve(2*M,(M**2).sum(2)[...,None])[...,0]
print('C3',C3)
for name,(g,ins) in B.items():
    for n,reps in ((1000,20),(8000,5),(32000,2),(100000,1)):
        a=[];o=[]
        for _ in range(reps):
            P=g(n);T=Delaunay(P).simplices
            a.append(len(T)/n); o.append((~ins(centres(P,T))).sum()/n**(2/3))
        m=np.mean(a);print(f"{name:11s} n={n:6d} S/n={m:.3f} (C3-S/n)*n^(1/3)={(C3-m)*n**(1/3):8.2f} ext/n^(2/3)={np.mean(o):8.2f}",flush=True)
