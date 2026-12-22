"""Floating-point sanity check only (not part of the proof): S(K), L_K^3 and the bound
S(K) <= (S(B)/L_B^3) L_K^3 for some bodies in R^3.  Tetrahedron value 0.0173979."""
import numpy as np
rng=np.random.default_rng(1); N=2_000_000
fT=6/(16*125**.5); RB=(9/715)/(5**-1.5/(4*np.pi/3))
def rej(ind,lo,hi,n):
    out=[];c=0;tot=0
    while c<n:
        x=rng.uniform(lo,hi,(n,3)); k=ind(x); out.append(x[k]); c+=k.sum(); tot+=n
    return np.concatenate(out)[:n], np.prod(np.array(hi)-np.array(lo))*c/tot
def ngon(n):
    a=2*np.pi*np.arange(n)/n
    return lambda x,s: np.all(x[:,0:1]*np.cos(a)+x[:,1:2]*np.sin(a)<=s[:,None]*np.cos(np.pi/n),axis=1)
o=lambda x: np.ones(len(x))
B={'tetrahedron':(lambda x:x.sum(1)<=1,[0]*3,[1]*3),
 'cube':(lambda x:x[:,0]<9,[0]*3,[1]*3),
 'octahedron':(lambda x:abs(x).sum(1)<=1,[-1]*3,[1]*3),
 'ball':(lambda x:(x**2).sum(1)<=1,[-1]*3,[1]*3),
 'triangular prism':(lambda x:x[:,0]+x[:,1]<=1,[0]*3,[1]*3),
 'triangular bipyramid':(lambda x:ngon(3)(x,1-abs(x[:,2])),[-1]*3,[1]*3),
 'even frustum pair, slope .5':(lambda x:ngon(3)(x,1-.5*abs(x[:,2])),[-1]*3,[1]*3),
 'square pyramid':(lambda x:ngon(4)(x,1-x[:,2]),[-1,-1,0],[1]*3),
 'pentagonal pyramid':(lambda x:ngon(5)(x,1-x[:,2]),[-1,-1,0],[1]*3),
 'cone':(lambda x:np.hypot(x[:,0],x[:,1])<=1-x[:,2],[-1,-1,0],[1]*3)}
for k,(ind,lo,hi) in B.items():
    x,V=rej(ind,lo,hi,4*N); y=x.reshape(4,N,3)
    S=abs(np.linalg.det(np.stack([y[i]-y[0] for i in(1,2,3)],1))).mean()/6/V
    L=np.sqrt(np.linalg.det(np.cov(x.T)))/V
    print(f"{k:28s} S={S:.6f} S/S_T={S/.01739793:.4f} L^3/f={L/fT:.4f} bound/S_T={RB*L/.01739793:.4f}")
