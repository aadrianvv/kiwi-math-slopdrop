#!/usr/bin/env python3
"""Referee's checks for d=3, independent of lassakproj/verify.py.
A: exact covering proof that every plane projection of the 12-point limit set P0 has diameter > 1.45.
B: own explicit system (L), exact; C: the same covering proof for it with bound > sqrt2;
D: polytope K_theta with exact rational vertices; minimal width from ALL candidate normals; effect of deleting p_j."""
from fractions import Fraction as Q
import itertools, math, sys
import numpy as np
dot=lambda x,y:sum(p*q for p,q in zip(x,y))
add=lambda x,y:tuple(p+q for p,q in zip(x,y)); sub=lambda x,y:tuple(p-q for p,q in zip(x,y))
mul=lambda c,x:tuple(c*p for p in x)
cross=lambda u,v:(u[1]*v[2]-u[2]*v[1],u[2]*v[0]-u[0]*v[2],u[0]*v[1]-u[1]*v[0])
H=Q(1,2)
# data, solved from the defining linear conditions rather than copied from the formulas
al,be=Q(161,163),Q(18,163)
a=[tuple(al if i==j else -be for j in range(3)) for i in range(3)]
def solve(A,r):
    D=dot(A[0],cross(A[1],A[2])); 
    if D==0: return None
    return mul(1/D,add(add(mul(r[0],cross(A[1],A[2])),mul(r[1],cross(A[2],A[0]))),mul(r[2],cross(A[0],A[1]))))
b=-dot(a[0],a[1])
assert all(dot(a[i],a[j])==(1 if i==j else -b) for i in range(3) for j in range(3))
y=[solve(a,[Q(0) if m==i else (1-b)/2 for m in range(3)]) for i in range(3)]
P0=[add(mul(s*H,a[i]),mul(t,y[i])) for i in range(3) for s in(1,-1) for t in(1,-1)]
# covering: on each face of [-1,1]^3 (up to sign: 3 faces) split squares; centre m, half side h.
# |P_n x| is Lipschitz in n: ||P_n x|-|P_n' x|| <= |x| sin angle(n,n') <= |x| dist(m, m')/|m| .
def cover(pts,bound2,name):
    """prove min over n of max over pairs |P_n x|^2 > bound2 (rational)."""
    X=[sub(p,q) for p,q in itertools.combinations(pts,2)]; X=[x for x in X if dot(x,x)>bound2]
    den=math.lcm(*[t.denominator for x in X for t in x]); XI=[tuple(int(t*den) for t in x) for x in X]
    N=[sum(t*t for t in x) for x in XI]; XF=np.array([[float(t) for t in x] for x in X]); NF=(XF**2).sum(1)
    up=lambda q:Q(math.isqrt(math.ceil(q*10**24))+1,10**12)            # rational upper bound of sqrt
    c=up(bound2); L=[up(Q(n,den*den)) for n in N]
    st=[(f,Q(0),Q(0),Q(1)) for f in range(3)]; cells=0; deep=0
    while st:
        f,s,t,h=st.pop(); m=[s,t]; m.insert(f,Q(1)); D=s.denominator*t.denominator
        M=[int(z*D) for z in m]; mm=sum(z*z for z in M)
        r=up(2*h*h/(Q(mm,D*D)))                                        # >= sin of the angle to any point of the cell
        mf=np.array([float(z) for z in m]); val=np.sqrt(np.maximum(NF-(XF@mf)**2/(mf@mf),0))-float(r)*np.sqrt(NF)
        ok=False
        for j in np.argsort(-val)[:3]:
            need=c+L[j]*r; g=sum(p*q for p,q in zip(XI[j],M))
            if Q(N[j]*mm-g*g,mm*den*den)>need*need: ok=True;break
        cells+=1
        if not ok:
            h2=h/2; deep=max(deep,h2.denominator)
            if h2.denominator>2**16: print("FAIL",name,m); return False
            st+=[(f,s+e*h2,t+k*h2,h2) for e in(1,-1) for k in(1,-1)]
    print("  %s: proved, diameter^2 > %s; %d cells, smallest half side 1/%d"%(name,bound2,cells,deep)); return True
print("A"); assert cover(P0,Q(145,100)**2,"P0"); assert cover(P0,Q(146,100)**2,"P0")
# B own system: angles -3,-1,1,3 (times s) in the plane (a_i,n_i), n_i ~ a_j-a_k = (al+be)(e_j-e_k)
def system(s,eta,order):
    U=[];P=[]
    for i in range(3):
        j,k=[m for m in range(3) if m!=i]; w=tuple(Q(int(m==j)-int(m==k)) for m in range(3))  # |w|^2=2, w.a_i=0
        assert dot(w,a[i])==0==dot(w,y[i])
        for (sg,ta),c in zip(order,(-3,-1,1,3)):
            q=c*s; u=mul(sg/(1+2*q*q),add(mul(1-2*q*q,a[i]),mul(2*q,w))); assert dot(u,u)==1
            U.append(u);P.append(add(mul(H,u),mul(ta*(1-eta),y[i])))
    g=min(H-abs(dot(x,U[i])) for j in range(12) for i in range(12) if i!=j for x in(P[j],sub(P[j],U[j])))
    assert all(dot(P[j],U[j])==H for j in range(12)); return U,P,g
order=[(1,1),(1,-1),(-1,1),(-1,-1)]
print("B"); s,eta=Q(1,2500),Q(1,80); U,P,g=system(s,eta,order); print("  smallest gap in (L): %.3e"%g); assert g>0
print("C"); assert cover(P,Q(2001,1000),"own system"); 
# D
def body(th):
    hs=[(u,H-th) for u in U]+[(mul(-1,u),H) for u in U]; V=set()
    UF=np.array([[float(t) for t in u] for u,_ in hs]); cF=np.array([float(c) for _,c in hs])
    for I in itertools.combinations(range(24),3):
        x=solve([hs[i][0] for i in I],[hs[i][1] for i in I])
        if x is None: continue
        if (UF@np.array([float(t) for t in x])-cF).max()>1e-9: continue
        if all(dot(u,x)<=c for u,c in hs): V.add(x)
    return sorted(V)
def width_exact(K,n):
    v=[dot(n,k) for k in K]; return (max(v)-min(v)),dot(n,n)
def minwidth(K):
    """all normals (p-q)x(r-s), p,q,r,s vertices: contains every facet normal and every edge-edge normal"""
    F=np.array([[float(t) for t in k] for k in K]); I=list(itertools.combinations(range(len(K)),2)); E=np.array([F[i]-F[j] for i,j in I])
    best=9;low=[];cnt=0
    for m in range(len(E)):
        N=np.cross(E[m],E[m+1:]); 
        if not len(N): continue
        l=np.linalg.norm(N,axis=1); k=l>1e-13; idx=np.nonzero(k)[0]; N=N[k]/l[k,None]; cnt+=len(N)
        if not len(N): continue
        v=N@F.T; w=v.max(1)-v.min(1); best=min(best,w.min()); low+=[(m,m+1+int(i)) for i in idx[w<1+1e-10]]
    return best,low,I,cnt
print("D")
for th in (Q(1,10**5),Q(1,2*10**6),Q(1,10**7),Q(1,10**8)):
    T=body(th); K=T+P; best,low,I,cnt=minwidth(K); seen=set(); worst=None
    for m,k in low[:20000]:
        n=cross(sub(K[I[m][0]],K[I[m][1]]),sub(K[I[k][0]],K[I[k][1]]))
        if n==(0,0,0): continue
        z=max(n,key=abs); n=mul(1/z,n)
        if n in seen: continue
        seen.add(n); w,nn=width_exact(K,n); r=w*w-nn; worst=r if worst is None else min(worst,r)
    dele=[]
    for j in range(12):
        K2=[k for k in K if k!=P[j]]; dele.append(float(width_exact(K2,U[j])[0]-1))
    wa=max(abs(width_exact(K,u)[0]-1) for u in U)  # 0 as soon as theta is below the gap in (L)
    assert wa==0 or th>g
    print("  theta=%s: %d vertices, %d candidate normals, float min width-1=%.2e; %d of %d near-minimal normals rechecked exactly, min(w^2-1)=%s; deleting p_j: width(a_j)-1 in [%.2e,%.2e]"%(th,len(K),cnt,best-1,len(seen),len(low),None if worst is None else float(worst),min(dele),max(dele)))
print("E  exact minimal width of K_theta, theta=1/2000000 (400-bit integers, ties rechecked in rationals; a few minutes)")
K=body(Q(1,2*10**6))+P; S=1<<400; KI=[tuple(round(t*S) for t in k) for k in K]
I=list(itertools.combinations(range(len(K)),2)); EI=[sub(KI[i],KI[j]) for i,j in I]; EQ=[sub(K[i],K[j]) for i,j in I]
seen=set(); bad=0; ex=0
for m in range(len(I)):
    for k in range(m+1,len(I)):
        n=cross(EI[m],EI[k]); mx=max(map(abs,n))
        if mx<(1<<540):                              # (nearly) parallel: decide exactly
            n=cross(EQ[m],EQ[k])
            if n==(0,0,0): continue
            q=1
        else:
            n0,n1,n2=n; v=[n0*x+n1*y_+n2*z for x,y_,z in KI]; w=max(v)-min(v); nn=(n0*n0+n1*n1+n2*n2)*S*S
            if (w*w-nn)*(10**30)>nn: continue        # w^2>1+1e-30, rounding: relative error of n and w is below 2^404/2^540 < 1e-40
            n=cross(EQ[m],EQ[k])
        z=max(n,key=abs); n=mul(1/z,n)
        if n in seen: continue
        seen.add(n); ex+=1; w,nn=width_exact(K,n)
        if w*w<nn: bad+=1
print("  %d edge pairs, %d distinct normals decided in exact arithmetic, normals with width<1: %d"%(len(I)*(len(I)-1)//2,ex,bad)); assert bad==0
print("DONE")
