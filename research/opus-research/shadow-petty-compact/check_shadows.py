"""Floating-point sanity checks (not part of the proof).
(1) 2*sum w_i |P_{u_i^perp}K| >= 3 |K|^{2/3} |Z|^{1/3} in R^3, Z = sum w_i[-u_i,u_i], K a random
    union of disjoint balls (nonconvex, disconnected), and K = Z-shaped/ball reference cases.
(2) mean k-shadow moment inequalities for two disjoint balls in R^3 (k=1,2).
Expected: every printed minimum ratio is >= 1 (up to grid error about 0.01)."""
import numpy as np, itertools
rng=np.random.default_rng(3)
def shadow_area(C,r,u,h=0.02):
    a=np.cross(u,[1,0,0] if abs(u[0])<.9 else [0,1,0]); a/=np.linalg.norm(a); b=np.cross(u,a)
    P=np.c_[C@a,C@b]; lo=(P-r[:,None]).min(0); hi=(P+r[:,None]).max(0)
    X,Y=np.meshgrid(np.arange(lo[0],hi[0],h),np.arange(lo[1],hi[1],h)); m=np.zeros(X.shape,bool)
    for p,s in zip(P,r): m|=(X-p[0])**2+(Y-p[1])**2<=s*s
    return m.sum()*h*h
def randK():
    C=[];r=[]
    while len(C)<rng.integers(2,12):
        c=rng.uniform(-1.5,1.5,3); s=rng.uniform(.2,.8)
        if all(np.linalg.norm(c-d)>=s+t for d,t in zip(C,r)): C.append(c); r.append(s)
    return np.array(C),np.array(r)
mn=9
for _ in range(400):
    C,r=randK(); N=rng.integers(3,8); U=rng.normal(size=(N,3)); U/=np.linalg.norm(U,axis=1)[:,None]; w=rng.random(N)
    V=4/3*np.pi*(r**3).sum()
    Z=8*sum(w[i]*w[j]*w[k]*abs(np.linalg.det(U[[i,j,k]])) for i,j,k in itertools.combinations(range(N),3))
    L=2*sum(wi*shadow_area(C,r,u) for wi,u in zip(w,U)); mn=min(mn,L/(3*V**(2/3)*Z**(1/3)))
print("weighted shadow inequality, minimum ratio over 400 random cases:",round(mn,4))
# polar shadow inequality for two unit balls at distance D: |K|^2 * mean(shadow^-3) <= ball value
S=rng.normal(size=(300,3)); S/=np.linalg.norm(S,axis=1)[:,None]
for D in (2.0,2.5,4.0):
    C=np.array([[0,0,0],[0,0,D]]); r=np.ones(2); V=8*np.pi/3
    q2=np.mean([shadow_area(C,r,u)**-3. for u in S])*V**2; b2=(4/3)**2*np.pi**-1
    wd=np.array([min(4.0,2+D*abs(u[2])) for u in S]); q1=np.mean(wd**-3)*V; b1=(4*np.pi/3)/8
    print("two balls, distance",D,": ball/K ratio k=2:",round(b2/q2,3)," k=1:",round(b1/q1,3))
