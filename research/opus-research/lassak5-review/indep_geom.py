#!/usr/bin/env python3
"""Independent numerics (evidence only).  Polygons are built from VERTICES, not from phi-chains.
Unknowns: n unit vectors.  Equations: dist(v_i, great circle of opposite side) = w (n equations) ; inequalities:
feet inside sides, convexity.  By Lassak's Theorem 13 (iff) these are exactly the reduced n-gons of thickness w.
Random walk on the solution manifold (dimension n-3 up to isometry) from the regular n-gon, lemmas tested on the way,
then barrier gradient ascent of the perimeter.   usage: indep_geom.py n w seed walks ascents"""
import numpy as np, sys
n,w,seed,st=int(sys.argv[1]),float(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]); rng=np.random.default_rng(seed)
u=lambda a:a/np.linalg.norm(a,axis=-1,keepdims=True)
dist=lambda a,b:np.arctan2(np.linalg.norm(np.cross(a,b),axis=-1),(a*b).sum(-1))
h1,h2=(n-1)//2,(n+1)//2; idx=np.arange(n)
scale=min(w,1.)                          # local coordinates scaled so that small w is well conditioned
def V(q): q=q.reshape(n,2)*scale; return u(np.column_stack([q,np.ones(n)]))
def data(v):
    a=v[(idx+h1)%n]; b=v[(idx+h2)%n]; N=u(np.cross(a,b)); s=(N*v).sum(1); t=u(v-s[:,None]*N); return a,b,N,s,t
def eq(q): v=V(q); return (np.arcsin(np.clip(data(v)[3],-1,1))-w)/scale
def ineq(q):
    v=V(q); a,b,N,s,t=data(v); f1=(np.cross(a,t)*N).sum(1); f2=(np.cross(t,b)*N).sum(1)
    m=(N*v[(idx+h2+1)%n]).sum(1)
    return np.concatenate([f1,f2,m])/scale
per=lambda q:(lambda v:dist(v,np.roll(v,-1,0)).sum())(V(q))
def tri(w):                              # regular triangle: circumradius rho, tan(w-rho)=tan(rho)cos(pi/3)
    lo,hi=0,w
    for _ in range(200):
        r=(lo+hi)/2
        if np.tan(w-r)>np.tan(r)*np.cos(np.pi/n0): lo=r
        else: hi=r
    return r
n0=3; r3=tri(w); L3=3*dist(np.array([np.sin(r3),0,np.cos(r3)]),np.array([-np.sin(r3)/2,np.sin(r3)*3**.5/2,np.cos(r3)]))
n0=n; rn=tri(w)
def regular(): 
    a=2*np.pi*idx/n; return (np.tan(rn)*np.column_stack([np.cos(a),np.sin(a)])/scale).ravel()
def thickness(v,m=4000):                 # pi - diam(polar polygon), sampled polar boundary vs exact arc maximum
    a=v; N=u(np.cross(a,np.roll(a,-1,0))); ts=np.linspace(0,1,m//n)[:,None]
    P=np.concatenate([u(N[i]*(1-ts)+N[(i+1)%n]*ts) for i in range(n)]); return np.pi-np.arccos(np.clip((P@P.T).min(),-1,1))
xf=lambda p:3*np.tan(p/2)**2
Sf=lambda t:t-4/3*np.arctan(np.sqrt(2)*np.sin(t/2)/np.sqrt(np.cos(t)))
W={}
def rec(k,x): W[k]=max(W.get(k,-9e9),float(x))
par=[0,0]
def test(q):
    v=V(q); a,b,N,s,t=data(v); C=[(j*h2)%n for j in range(n)]   # chord order
    M=u(np.cross(v,t)); o=[];ph=[];c=[];F=[]
    for j in range(n):
        i,k=C[j],C[(j+1)%n]; x=np.cross(M[i],M[k]); x=u(x)*np.sign(x@v[i]); 
        T=lambda o,z:u(z-(z@o)*o)
        ph.append(np.arccos(np.clip(T(x,v[i])@T(x,t[k]),-1,1))); o.append(x); c.append(dist(x,v[i])); F.append(dist(v[i],t[k]))
        rec("congruence",abs(dist(x,v[i])-dist(x,v[k]))/w); rec("order: foot between",abs(dist(v[i],t[k])+dist(t[k],v[(i+1)%n])-dist(v[i],v[(i+1)%n]))/w)
    o=np.array(o);ph=np.array(ph);c=np.array(c);F=np.array(F); Phi=ph.sum();E=Phi-np.pi; L=per(q); X=xf(ph).sum()
    s=c-w/2
    rec("perim-2 sum F",abs(L-2*F.sum())/w); rec("ratio L/L3",L/L3); rec("phi-pi/3",ph.max()-np.pi/3); rec("-E",-E); rec("E/Sum S",E/np.maximum(Sf(np.minimum(ph,np.pi/3)),0).sum())
    rec("Lemma 4a",(s-np.arcsin(1/3)/2*xf(ph)).max())
    rec("Lemma 2",(F/L3*6*np.pi/3-(ph-Sf(ph))).max())
    d=dist(o[:,None],o[None]); rec("Lemma 6",Phi**2-np.pi**2-(np.outer(ph,ph)*d**2).sum()/2)
    R=s.sum()/2; rec("Lemma 7 E-Phi(1-cosR)",E-Phi*(1-np.cos(R))); rec("diam o-(s sum)",d.max()-s.sum())
    p=u(rng.random(n)@o); rec("Lemma 5: sum phi cos r - pi",(ph*(o@p)).sum()-np.pi)
    # exact longitude integral about p by direct tracking of the pole
    tot=0; e1=u(np.cross(p,[.3,.4,.9]));e2=np.cross(p,e1); lon=lambda N:np.arctan2(N@e2,N@e1); sg=1.
    for j in range(n):
        A=M[C[j]]*(-1)**j; B=M[C[(j+1)%n]]*(-1)**(j+1); 
        dl=(lon(B)-lon(A)+np.pi)%(2*np.pi)-np.pi; tot+=dl; rec("pole step = phi",abs(dist(A,B)-ph[j]))
        rr=np.arccos(p@o[j]); rec("Lambda bounds",max(dl-ph[j]/np.cos(rr),ph[j]*np.cos(rr)-dl))
    rec("total longitude - pi",abs(tot-np.pi))
    if X>=2.12:
        g=np.sort(np.argsort(-ph)[:3]); gg=[(g[1]-g[0]-1)%2,(g[2]-g[1]-1)%2]; par[int(sum(gg)>0)]+=1
    return L/L3
# --- walk on the (n-3)-dimensional solution manifold: tangent step + Gauss-Newton correction
def jac(f,q,h=1e-6):
    return np.array([(f(q+h*e)-f(q-h*e))/(2*h) for e in np.eye(len(q))]).T
def project(q):
    for _ in range(12):
        r=eq(q)
        if np.abs(r).max()<1e-13: break
        q=q-np.linalg.lstsq(jac(eq,q),r,rcond=None)[0]
    return q if np.abs(eq(q)).max()<1e-11 else None
def null(q): return np.linalg.svd(jac(eq,q))[2][n:]      # n equations: tangent space incl. 3 rigid motions
OFF=np.array([[k not in ((i+h1)%n,(i+h2)%n) for k in range(n)] for i in range(n)])
def convex(q): v=V(q); return (data(v)[2]@v.T)[OFF].min()>0      # ALL vertices on the inner side of EVERY side line
# (without this global test the walk can jump to locally convex star polygons of winding number 3, which are not convex bodies)
good=lambda q:q is not None and np.isfinite(q).all() and ineq(q).min()>0 and convex(q)
def walk(q,steps,size):
    for _ in range(steps):
        Z=null(q); d=rng.normal(size=len(Z))@Z; p=project(q+size*rng.random()**2*d)
        if good(p): q=p
    return q
def climb(q):                            # barrier ascent; barrier weight -> 0
    for eps in 10.**-np.arange(2,9):
        obj=lambda q:per(q)/L3+eps*np.log(np.maximum(ineq(q),1e-300)).sum(); step=.3; f0=obj(q)
        for _ in range(60):
            Z=null(q); g=np.array([(obj(q+1e-7*z)-obj(q-1e-7*z))/2e-7 for z in Z])@Z
            g/=np.linalg.norm(g)+1e-300; done=False
            while step>1e-9:
                p=project(q+step*g)
                if good(p) and obj(p)>f0+1e-15: q=p;f1=obj(p);done=True;break
                step/=2.5
            if not done: break
            f0=f1; step*=3
    return q
best=[];cnt=0
q0=project(regular()); assert good(q0)
for k in range(st):
    q=q0
    for _ in range(12):
        q=walk(q,15,rng.choice([.05,.2,.6])); test(q); cnt+=1
    if k<4: rec("thickness error",abs(thickness(V(q))-w))
    if k<int(sys.argv[5]):
        q=climb(q); best.append((per(q)/L3,q)); test(q); cnt+=1
best.sort(key=lambda z:-z[0])
print(f"n={n} w={w}: polygons tested {cnt}; best ratio-1 after ascent {[f'{b[0]-1:.2e}' for b in best]}; parity(X>=2.12) even/odd {par}")
print("  "+"; ".join(f"{a} {b:.1e}" for a,b in W.items()))
if best: v=V(best[0][1]); print("   sides of best / triangle side:",np.round(dist(v,np.roll(v,-1,0))/(L3/3),4),flush=True)
