"""Referee's floating-point checks (not proofs).  ~1 minute, numpy only.
T1 k=1 in R^3: ball+segment, shell, ball with cavity, two balls -> ratio A_1(K)/A_1(B_K) >= 1, =1 only for null additions
T2 Theorem D, two unit balls at distance D>=2: the ellipsoid (1,1,2) has the same volume; min(psi_K-psi_L) >= 0 ?
T3 (1) for near-extremal data: K = U^3, U two intervals (8 cubes); mu on caps of half-angle d round the axes
T4 two balls of radius 1 in R^4, k=2: moments -(k+1)=-3 (Theorem E) and -4 (open case)
T5 constants in Theorem B for the ball and for an ellipsoid
"""
import numpy as np
from math import pi,gamma
rng=np.random.default_rng(1)
kap=lambda n: pi**(n/2)/gamma(n/2+1)
def gauss(a,b,m=4000):
    x=(np.arange(m)+.5)/m*(b-a)+a; return x,(b-a)/m
def lens_union(d):                         # area of union of two unit discs, centres at distance d
    s=np.clip(np.asarray(d,float)/2,0,1); return 2*pi-(2*np.arccos(s)-2*s*np.sqrt(1-s*s))
# T1: c=|u.e| is uniform on [0,1] in R^3
c,h=gauss(0,1,200000)
def ratio1(w,V): r=(V/kap(3))**(1/3); return (np.sum(w**-3.)*h)**(-1/3)/(2*r)
print("T1 ball                         ",ratio1(2+0*c,kap(3)))
print("T1 ball + point at distance 5   ",ratio1(2+0*c,kap(3)),"(point adds a null set to every line shadow)")
for L in (.1,1.): print("T1 ball + radial far segment, length",L,ratio1(2+np.where(5*c>1,L*c,np.maximum(0,(5+L)*c-1)),kap(3)))
for q in (.1,.5,.9,.99): print("T1 ball minus concentric open ball of radius",q,ratio1(2+0*c,kap(3)*(1-q**3)))
for D in (2,3,10,1000): print("T1 two unit balls, distance",D,ratio1(np.minimum(4.,2+D*c),2*kap(3)))
# T2
s,_=gauss(0,1,100001); ell=pi*np.sqrt(1+3*s*s)  # s=sin(angle to axis)
for D in (2,2.5,4,50): g=lens_union(D*s)-ell; print("T2 distance",D,"min(psi_K-psi_L)=",g.min(),"at sin=",s[g.argmin()])
# T3
def shadow_cubes(u,gap,N=700):
    a=np.eye(3)[np.argmin(abs(u))]; e=np.cross(u,a); e/=np.linalg.norm(e); f=np.cross(u,e); B=np.c_[e,f]
    corners=np.array([[i,j,k] for i in (0,1+gap) for j in (0,1+gap) for k in (0,1+gap)],float)
    allp=(np.array([[i,j,k] for i in (0,2+gap) for j in (0,2+gap) for k in (0,2+gap)],float))@B
    lo,hi=allp.min(0),allp.max(0); X=[lo[t]+(np.arange(N)+.5)/N*(hi[t]-lo[t]) for t in (0,1)]
    P=np.stack(np.meshgrid(*X,indexing='ij'),-1).reshape(-1,2); m=np.zeros(len(P),bool)
    # projected unit cube = {y : |(y-centre).n_i| <= half width}, n_i normal to the projected edges
    for cr in corners:
        y=P-(cr+.5)@B; ok=np.ones(len(P),bool)
        for i in range(3):
            n=np.array([-B[i,1],B[i,0]]); w=.5*sum(abs(B[t]@n) for t in range(3)); ok&=abs(y@n)<=w
        m|=ok
    return m.mean()*(hi-lo).prod()
import itertools
for d in (0.,.02,.1,.3):
    U=[]
    for ax in range(3):
        for _ in range(8):
            v=np.eye(3)[ax]+d*np.array([rng.normal() for _ in range(3)])*(np.arange(3)!=ax); U.append(v/np.linalg.norm(v))
    U=np.array(U); w=np.ones(len(U))
    Z=8*sum(w[i]*w[j]*w[k]*abs(np.linalg.det(U[[i,j,k]])) for i,j,k in itertools.combinations(range(len(U)),3))
    print("T3 tilt",d,"ratio (1):",2*sum(shadow_cubes(u,.5) for u in U)/(3*8**(2/3)*Z**(1/3)))
# T4: |P_F e|^2 is uniform on [0,1] for F in G(4,2)
t,ht=gauss(0,1,200000); ball=pi*2**.5
for D in (2,3,10,1000):
    A=lens_union(D*np.sqrt(t)); print("T4 distance",D,[round(float((np.sum(A**-p)*ht)**(-1/p)/ball),4) for p in (3.,4.)])
# T5
n=3
for a,cc in ((1,1),(1,3),(1,.2)):
    psi=pi*a*a*cc*np.sqrt((1-c*c)/a**2+c*c/cc**2); print("T5",a,cc,4*pi*np.sum(psi**-3.)*h/(n*(kap(3)/kap(2))**3*(kap(3)*a*a*cc)**-2))
