#!/usr/bin/env python3
"""Exact (rational) sanity check of the chart construction in PROOF.md for N = 9.

For random, highly degenerate 9-gons (polar points u_1..u_9 with clusters at many
different scales, down to about 10^-40, and 0 displaced from the crossing of the
diagonals by a tiny amount) the script searches for a chart of the form used in the
proof, with parameters from the FIXED finite list below, and checks exactly
  * all slack weights are positive and at most CMAX,
  * the two relations and h hold as identities against (1,u_i),
  * h takes a negative value at a nonnegative kernel vector (interior recession direction).
This is a test of the proof, not a part of it.
usage: check_charts.py [number of polygons] [seed]
"""
import sys, random, itertools
from fractions import Fraction as F
CMAX=F(200); DS=[F(1,8),F(1,64),F(1,512)]
def det(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def rel(U,X):
    """X sorted cyclically: weights of u0+u2=u1+u3 relation, max 1"""
    a,b,c,d=[U[i] for i in X]
    w=[det(b,c,d),det(a,c,d),det(a,b,d),det(a,b,c)]
    m=max(w); return [x/m for x in w]
def bary(p,q,r,o):
    D=det(p,q,r)
    if D==0: return None
    return [det(o,q,r)/D,det(p,o,r)/D,det(p,q,o)/D]
O=(F(0),F(0))
def polygon(rng,N=9):
    kind=rng.random()
    t=lambda k: F(rng.randint(1,9),10)*F(1,10**rng.choice([0,0,1,1,2,3,5,8,12,20,30][:k]))
    if kind<.5:   # quadrilateral with 0 almost at the crossing of the diagonals
        a=[(F(1),F(0)),(F(0),F(rng.randint(4,10),10)),(-F(rng.randint(4,10),10),F(0)),(F(0),-F(rng.randint(4,10),10))]
        s=(rng.choice([-1,1])*t(11)/10,rng.choice([-1,1])*t(11)/10)
        P=[(x-s[0],y-s[1]) for x,y in a]
    else:
        P=[(F(1),F(0)),(F(-1,2)+t(3)/10,F(4,5)),(F(-1,2),F(-4,5)-t(3)/10)]
    while len(P)<N:
        n=len(P); i=rng.randrange(n) if rng.random()<.5 else rng.choice([0,n-1])
        z,p,q,r=P[i-1],P[i],P[(i+1)%n],P[(i+2)%n]
        # apex of the free triangle beyond edge pq (or a point far out if the neighbours do not meet)
        l=t(11)
        if rng.random()<.5: l=1-l
        if not 0<l<1: continue
        m=(p[0]+l*(q[0]-p[0]),p[1]+l*(q[1]-p[1]))
        nrm=(q[1]-p[1],-(q[0]-p[0]))
        h=t(11)
        for _ in range(400):
            v=(m[0]+h*nrm[0],m[1]+h*nrm[1])
            if det(z,p,v)>0 and det(p,v,q)>0 and det(v,q,r)>0 and abs(v[0])<=F(3,2) and abs(v[1])<=F(3,2): break
            h/=7
        else: continue
        P.insert(i+1,v)
    assert all(det(P[i],P[j],P[k])>0 for i,j,k in itertools.combinations(range(N),3))
    return P
def eta_list():
    for c,d in ((-1,0),(-1,1),(-1,-1),(0,-1),(1,-1)):
        for w in (-1,0,1): yield (w,0,c,d)
def find(U,rng):
    N=len(U); quads=list(itertools.combinations(range(N),4)); rng.shuffle(quads)
    gam=[g for g in itertools.product((0,1),repeat=4) if any(g)]; gam.sort(key=lambda g:-sum(g))
    for X in quads:
        r=rel(U,X); iw=r.index(max(r)); w=X[iw]; b=X[(iw+2)%4]; c=X[(iw+1)%4]; d=X[(iw+3)%4]
        rT={b:r[(iw+2)%4],c:r[(iw+1)%4],d:r[(iw+3)%4],w:F(1)}
        rest=[i for i in range(N) if i==w or i not in X]
        for m1,m2 in itertools.combinations(rest,2):
            Y=[i for i in rest if i not in(m1,m2)]; ry=rel(U,Y)
            for g in gam:
                G=sum(a*x for a,x in zip(g,ry))
                if G<F(1,20): continue
                q=tuple(sum(a*x*U[i][k] for a,x,i in zip(g,ry,Y))/G for k in(0,1))
                D0=abs(det(U[m1],U[m2],q))
                if D0<F(1,50): continue
                al=bary(U[m1],U[m2],q,O)
                if min(al)<=0: continue
                lam={m1:al[0],m2:al[1]}
                for x,i in zip(ry,Y): lam[i]=al[2]*x/G
                j=0 if w==m1 else 1 if w==m2 else 2
                for t in(b,c,d): lam[t]=lam[w]*rT[t]
                comp={i:2 for i in Y}; comp[m1]=0; comp[m2]=1
                for t in(b,c,d): comp[t]=j
                h0=[F(0)]*N; h0[m1]=h0[m2]=F(1)
                for a,i in zip(g,Y): h0[i]=F(a)
                for eta in eta_list():
                    E=[sum(e*lam[i]*((F(1),)+tuple(U[i]))[k] for e,i in zip(eta,(w,b,c,d))) for k in range(3)]
                    # beta_l(E): linear extension of barycentric coordinates
                    be=[]
                    T=[U[m1],U[m2],q]; Dt=det(*T)
                    for l in range(3):
                        A,B=T[(l+1)%3],T[(l+2)%3]
                        # affine function det(A,B,.)/Dt = c0+c1x+c2y
                        c0=A[0]*B[1]-A[1]*B[0]; c1=A[1]-B[1]; c2=B[0]-A[0]
                        be.append((c0*E[0]+c1*E[1]+c2*E[2])/Dt)
                    for D in DS:
                        den=al[j]+D*be[j]
                        if den<=0: continue
                        s=[None]*3; s[j]=al[j]/den
                        for l in range(3):
                            if l!=j: s[l]=1-D*s[j]*be[l]/al[l]
                        if min(s)<=0: continue
                        L=[s[comp[i]]*lam[i] for i in range(N)]
                        if max(L)>CMAX: continue
                        h=h0[:]
                        for e,i in zip(eta,(w,b,c,d)): h[i]+=D*e
                        # exact verification
                        hat=lambda i:(F(1),)+tuple(U[i])
                        for k in range(3):
                            assert L[w]*hat(w)[k]+L[b]*hat(b)[k]==L[c]*hat(c)[k]+L[d]*hat(d)[k]
                            assert L[Y[0]]*hat(Y[0])[k]+L[Y[2]]*hat(Y[2])[k]==L[Y[1]]*hat(Y[1])[k]+L[Y[3]]*hat(Y[3])[k]
                            assert sum(h[i]*L[i]*hat(i)[k] for i in range(N))==(1 if k==0 else 0)
                        assert min(L)>0 and min(h[b]+h[c],h[b]+h[d])<0<sum(h)
                        return dict(w=w,T=(b,c,d),m=(m1,m2),Y=Y,g=g,eta=eta,D=D,alpha_min=min(al),lam_max=max(L))
    return None
if __name__=="__main__":
    n=int(sys.argv[1]) if len(sys.argv)>1 else 100; seed=int(sys.argv[2]) if len(sys.argv)>2 else 1
    rng=random.Random(seed); bad=0; worst=F(0); small=0; deg=F(1); used=set()
    for _ in range(n):
        U=polygon(rng); r=find(U,rng)
        deg=min(deg,min(det(U[i-2],U[i-1],U[i]) for i in range(9)))
        if r is None: bad+=1; print("NOT FOUND",[(float(x),float(y)) for x,y in U]); continue
        worst=max(worst,r['lam_max']); small+=r['alpha_min']<F(1,1000)
        used.add((r['g'],r['eta'],r['D']))
    print(f"polygons {n}, failures {bad}, charts with an almost vanishing barycentric weight {small}, "
          f"largest slack weight used {float(worst):.3g}, smallest consecutive determinant {float(deg):.1e}")
