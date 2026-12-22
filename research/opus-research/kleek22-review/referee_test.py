#!/usr/bin/env python3
"""Referee's tests for the K22 proof (N=3k), exact rationals. Independent of the author's scripts.
Follows the PROOF deterministically (Step 1 triple removal keeping the heaviest vertex, Lemma 6
structure, Step 3 sign rule), it does not search over eta.  eps=10^-12 plays the infinitesimal,
"standard part zero" means < 10^-7.
usage: referee_test.py MODE COUNT SEED   MODE = hex4 | lemma6 | chart9 | chart12 | chart15 | glue (COUNT = number of blocks)
"""
import sys,random,itertools
from fractions import Fraction as F
import os
EPS=F(1,10**int(os.environ.get("EPSEXP","12"))); TOL=F(1,10**7)
def det(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
O=(F(0),F(0))
def scale(r,p0=.45): return F(1) if r.random()<p0 else EPS**r.choice([1,1,2,3,5])
def chain(r,m):
    """m edges, x from 0 to 1, slopes strictly decreasing, ends at height 0"""
    dx=[F(r.randint(1,9))*scale(r) for _ in range(m)]
    if all(x<TOL for x in dx): dx[r.randrange(m)]=F(1)
    t=sum(dx); dx=[x/t for x in dx]
    s=[F(0)]
    for _ in range(m-1): s.append(s[-1]-F(r.randint(1,9))*scale(r))
    av=sum(a*b for a,b in zip(dx,s)); s=[a-av for a in s]
    P=[(F(0),F(0))]
    for a,b in zip(dx,s): P.append((P[-1][0]+a,P[-1][1]+a*b))
    return P
def polygon(r,N):
    while True:
        m=r.randint(1,N-1)
        up=chain(r,m); lo=[(x,-y) for x,y in chain(r,N-m)]
        P=lo[:-1]+up[::-1][:-1]            # counterclockwise
        hgt=max(y for x,y in P)-min(y for x,y in P); P=[(x,y/hgt) for x,y in P]
        t=r.random(); 
        if t<.2:
            w=[F(r.randint(1,9)) for _ in P]; W=sum(w); o=tuple(sum(a*p[k] for a,p in zip(w,P))/W for k in(0,1))
        else:
            i,j,k,l=sorted(r.sample(range(N),4)); a,b,c,d=P[i],P[j],P[k],P[l]
            if t<.8:                       # crossing of diagonals
                x,y=det(b,c,d),det(a,b,d); o=tuple((x*a[q]+y*c[q])/(x+y) for q in(0,1))
            else: 
                x=F(r.randint(1,9),10); o=tuple(x*a[q]+(1-x)*c[q] for q in(0,1))
            s=scale(r,.1)/r.choice([1,10,100]); o=tuple(z+s*F(r.randint(-9,9),10)+s*scale(r,.3)*F(r.randint(-9,9),17) for z in o)
        P=[(x-o[0],y-o[1]) for x,y in P]
        # 0 well inside the hull of the positions
        ok=True
        for i in range(N):                 # distance of 0 to every edge line at least 3/100 (sup-norm)
            p,q=P[i-1],P[i]
            if det(p,q,O)<F(3,100)*max(abs(p[0]-q[0]),abs(p[1]-q[1])): ok=False;break
        if ok:
            assert all(det(P[i],P[j],P[k])>0 for i,j,k in itertools.combinations(range(N),3)); return P
def wt(U,X):
    a,b,c,d=[U[i] for i in X]; w=[det(b,c,d),det(a,c,d),det(a,b,d),det(a,b,c)]; m=max(w); return [x/m for x in w]
def bary(p,q,r,o=O):
    D=det(p,q,r); return D,[det(o,q,r)/D,det(p,o,r)/D,det(p,q,o)/D]
GAM=sorted(itertools.product((0,1,8,64),repeat=4),key=lambda g:(g!=(1,1,1,1),max(g),sum(g)))[:-1]
GAM=[g for g in GAM if any(g)]
GAM0=[g for g in GAM if max(g)==1]
def lemma6(U,V,h1=F(1,2000)):
    b=lemma6a(U,V,h1,GAM0)
    return b if b and b[0]>F(1,100) else lemma6a(U,V,h1,GAM) or b
def lemma6a(U,V,h1,GAM):
    """best structure: maximise the quality; returns None if (H1)-(H3) not attained"""
    best=None
    for m1,m2 in itertools.combinations(V,2):
        X=[i for i in V if i not in(m1,m2)]; lx=wt(U,X)
        for g in GAM:
            G=sum(a*b for a,b in zip(g,lx))/max(g)
            if G<h1: continue
            G*=max(g); q=tuple(sum(a*b*U[i][k] for a,b,i in zip(g,lx,X))/G for k in(0,1))
            D=det(U[m1],U[m2],q)
            if abs(D)<h1: continue
            _,al=bary(U[m1],U[m2],q)
            if min(al)<=0: continue
            srt=sorted(al)
            if srt[1]<h1: continue          # two small weights
            qual=min(srt[1],abs(D))*(2 if srt[0]>h1 else 1)
            if best is None or qual>best[0]: best=(qual,m1,m2,X,lx,[F(a) for a in g],G,q,al)
        if best and best[0]>F(1,20): break
    return best
def posF(U):
    N=len(U)
    best=max(((min(bary(U[a],U[b],U[c])[1]) if det(U[a],U[b],U[c])>F(1,10**5) else F(-1)),(a,b,c)) for a,b,c in itertools.combinations(range(N),3))
    if best[0]>F(1,1000): return best[1]
    def marg(S): 
        n=len(S); m=F(9)
        for i in range(n):
            p,q=U[S[i]],U[S[(i+1)%n]]; L=max(abs(p[0]-q[0]),abs(p[1]-q[1]))
            if L<F(1,10**5): return F(-1)
            m=min(m,det(p,q,O)/L)
        return m
    return max((marg(S),S) for S in itertools.combinations(range(N),4))[1]
def sgn(x): return (x>0)-(x<0)
def chart(U,r):
    N=len(U); k=N//3; Fs=set(posF(U)); cur=list(range(N)); rel=[]
    for j in range(k-2):
        Q=sorted(r.sample([i for i in cur if i not in Fs],4)); w=wt(U,Q); t=w.index(max(w))
        W,B,C,D=Q[t],Q[(t+2)%4],Q[(t+1)%4],Q[(t+3)%4]; rel.append((W,B,C,D,[w[(t+2)%4],w[(t+1)%4],w[(t+3)%4]]))
        cur=[i for i in cur if i not in(B,C,D)]
    st=lemma6(U,cur)
    if st is None: return 'lemma6',None
    _,m1,m2,X,lx,g,G,q,al=st
    lam={m1:al[0],m2:al[1]}; comp={m1:0,m2:1}
    for i,a in zip(X,lx): lam[i]=al[2]*a/G; comp[i]=2
    for W,B,C,D,w in reversed(rel):
        for i,a in zip((B,C,D),w): lam[i]=lam[W]*a; comp[i]=comp[W]
    h0=[F(0)]*N; h0[m1]=h0[m2]=F(1)
    for i,a in zip(X,g): h0[i]=a
    w,b,c,d,_=rel[0]; j=comp[w]
    T=[U[m1],U[m2],q]; Dt=det(*T)
    def beta(l,v):
        A,B=T[(l+1)%3],T[(l+2)%3]
        return ((A[0]*B[1]-A[1]*B[0])*v[0]+(A[1]-B[1])*v[1]+(B[0]-A[0])*v[2])/Dt
    hat=lambda i:(F(1),)+tuple(U[i])
    l0=min(range(3),key=lambda l:al[l])
    if al[l0]>F(1,1000) or l0==j: eta={c:-1}
    else:
        Bv={i:lam[i]/al[j]*beta(l0,hat(i)) for i in(w,c,d)}; s=max(Bv,key=lambda i:abs(Bv[i]))
        ip=c if s!=c else d; eta={ip:-1,s:-sgn(Bv[s])}
    E=[sum(e*lam[i]/al[j]*hat(i)[t] for i,e in eta.items()) for t in range(3)]
    be=[beta(l,E) for l in range(3)]
    if al[l0]<=F(1,1000) and l0!=j: assert be[l0]<=0
    for n in range(2,40):
        Dd=F(1,2**n); den=1+Dd*be[j]
        if not F(1,2)<=den<=2: continue
        s=[None]*3; s[j]=1/den
        for l in range(3):
            if l!=j: s[l]=1-Dd*s[j]*al[j]*be[l]/al[l]
        if min(s)>=F(1,4): break
    else: return 'D',None
    L=[s[comp[i]]*lam[i] for i in range(N)]; h=h0[:]
    for i,e in eta.items(): h[i]+=Dd*e
    R=[]
    for W,B,C,D,_ in rel: v=[0]*N; v[W]=v[B]=1; v[C]=v[D]=-1; R.append(v)
    v=[0]*N; v[X[0]]=v[X[2]]=1; v[X[1]]=v[X[3]]=-1; R.append(v)
    for t in range(3):
        for v in R: assert sum(v[i]*L[i]*hat(i)[t] for i in range(N))==0
        assert sum(h[i]*L[i]*hat(i)[t] for i in range(N))==(t==0)
    assert min(L)>0
    cp=min((c,d),key=lambda i:h[i]); z=[F(1)]*N; f=sum(h)/-h[cp]; z[b]+=f; z[cp]+=f
    assert h[b]==0 and sum(a*b for a,b in zip(h,z))==0 and min(z)>0 and all(sum(a*b for a,b in zip(v,z))==0 for v in R)
    return 'ok',dict(L=L,D=Dd,small=al[l0]<TOL,l0j=l0==j,R=R,h=h,z0=z,U=U)
def hex4(n,r):
    bad=0
    for _ in range(n):
        U=polygon(r,6); 
        ok=False
        for i in range(6):
            a,b,X=i,(i+1)%6,[(i+t)%6 for t in(2,3,4,5)]
            x=wt(U,X); s=sum(x); q=tuple(sum(p*U[t][k] for p,t in zip(x,X))/s for k in(0,1))
            if det(U[a],U[b],q)>0 and min(bary(U[a],U[b],q)[1])>0:
                al=bary(U[a],U[b],q)[1]; z=[al[0],al[1]]+[al[2]*p/s for p in x]; lab=[a,b]+X
                assert sum(z)==1 and z[2]-z[3]+z[4]-z[5]==0 and all(sum(c*U[t][k] for c,t in zip(z,lab))==0 for k in(0,1)); ok=True;break
        bad+=not ok
    print('hexagons',n,'not covered by the 4-polytope',bad)
def solve(A,b):
    n=len(A); M=[list(map(F,r))+[F(c)] for r,c in zip(A,b)]; rk=0
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; q=M[c][c]; M[c]=[x/q for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]!=0: f=M[i][c]; M[i]=[x-f*y for x,y in zip(M[i],M[c])]
    return [r[-1] for r in M]
if __name__=='__main__':
    mode,n,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); r=random.Random(seed)
    if mode=='hex4': hex4(n,r)
    if mode=='lemma6':
        bad=0; sm=0; w=F(9)
        for _ in range(n):
            U=polygon(r,6); s=lemma6(U,range(6))
            if s is None: bad+=1; print('FAIL',[(float(a),float(b)) for a,b in U]); continue
            sm+=min(s[-1])<TOL; w=min(w,s[0])
        print('hexagons',n,'failures',bad,'non-robust (one infinitesimal weight)',sm,'worst quality %.2g'%w)
    if mode.startswith('chart'):
        N=int(mode[5:]); c={}; mx=F(0); mD=F(1); sm=lj=0
        for _ in range(n):
            U=polygon(r,N); s,x=chart(U,r); c[s]=c.get(s,0)+1
            if x is None: print('FAIL',s,[(float(a),float(b)) for a,b in U]); continue
            mx=max(mx,max(x['L'])); mD=min(mD,x['D']); sm+=x['small']; lj+=x['small'] and x['l0j']
        print(f'N={N}',c,'max slack weight %.3g'%mx,'min D %.3g'%mD,'with infinitesimal alpha',sm,'(in component j:',lj,')')

    if mode=='glue':     # N=9, dimension 6: exact check that all blocks satisfy z_i>=0 of every chart (Section 7)
        Cs=[]
        while len(Cs)<n:
            st,x=chart(polygon(r,9),r)
            if x and (len(Cs)%2 or x['small']): Cs.append(x)
        d=6; seen=set(); pts=[]
        while len(pts)<n:                # rational points of the unit sphere (stereographic)
            t=[F(r.randint(-3,3),r.randint(1,3)) for _ in range(5)]; q=sum(a*a for a in t)
            p=tuple([2*a/(1+q) for a in t]+[(q-1)/(q+1)])
            if p not in seen: seen.add(p); pts.append(p)
        dot=lambda a,b: sum(x*y for x,y in zip(a,b))
        def ortho(vs,m):                 # rational orthogonal basis of the complement of vs in Q^m
            B=[list(v) for v in vs]; k=len(B)
            for i in range(m):
                v=[F(i==t) for t in range(m)]
                for b in B: f=dot(v,b)/dot(b,b); v=[x-f*y for x,y in zip(v,b)]
                if any(v): B.append(v)
            return B[k:]
        for x,p in zip(Cs,pts):
            hv=x['h']; H=sum(hv); x['c']=[1/H]*9; x['a']=x['z0']
            rows=[]                      # orthogonalise the three equations and z0
            for v in x['R']+[hv,x['z0']]:
                v=list(map(F,v))
                for b in rows: f=dot(v,b)/dot(b,b); v=[s-f*t for s,t in zip(v,b)]
                rows.append(v)
            x['Bm']=ortho(rows,9); assert len(x['Bm'])==5 and all(dot(b,v)==0 for b in x['Bm'] for v in x['R']+[hv])
            x['p']=p; x['V']=ortho([p],6); x['Vn']=[dot(v,v) for v in x['V']]
            C=max(x['L']); x['Rad']=4*max(C,1/H)
            mn=min((1-dot(p,q)) for q in pts if q!=p)
            big=max(abs(x['Bm'][m][i])*sum(map(abs,x['V'][m]))/x['Vn'][m] for m in range(5) for i in range(9))
            x['tau']=min(x['a'])*mn/(20*big)
        def coord(x,pt):                 # pt = p + rho(-tau y0 p + sum y'_m V_m)  -> z (exact)
            y0=(1-dot(pt,x['p']))/(x['rho']*x['tau']); y=[dot(pt,v)/n_/x['rho'] for v,n_ in zip(x['V'],x['Vn'])]
            return [x['c'][i]+x['a'][i]*y0+sum(y[m]*x['Bm'][m][i] for m in range(5)) for i in range(9)]
        # vertices of each block {0<=z<=Rad}: boxes in y are enough (superset): bound |y| from |z|<=Rad
        for x in Cs:
            zz=dot(x['z0'],x['z0']); e=[u-v for u,v in zip([F(0)]*9,x['c'])]
            by=[ (max(x['Rad'],1/sum(x['h']))*sum(map(abs,b))/dot(b,b)) for b in [x['z0']]+x['Bm']]
            x['by']=by; ext=x['tau']*by[0]+sum(b*sum(map(abs,v)) for b,v in zip(by[1:],x['V'])); x['rho']=None; x['ext']=ext
        delta=F(1,2)
        def place(x,rho,sg): 
            return tuple(x['p'][t]+rho*(-x['tau']*sg[0]*x['by'][0]*x['p'][t]+sum(sg[m+1]*x['by'][m+1]*x['V'][m][t] for m in range(5))) for t in range(6))
        while True:
            for x in Cs: x['rho']=delta/x['ext']
            ok=True
            for s in Cs:
                for t in Cs:
                    if s is t: continue
                    for sg in itertools.product((-1,1),repeat=6):   # corners of a box containing block t
                        if min(coord(s,place(t,t['rho'],sg)))<=0: ok=False;break
                    if not ok:break
                if not ok:break
            if ok: break
            delta/=4
            if delta<F(1,4**40): break
        print('blocks',n,'all blocks inside the z>=0 half-spaces of all charts (exact):',ok,'delta %.2g'%delta)
        for x in Cs:                     # the target plane lies in the block and has exactly the right sides
            U,L=x['U'],x['L']; W=[solve([U[i],U[(i+1)%9]],[1,1]) for i in range(9)]
            for w in W:
                z=[L[i]*(1-dot(U[i],w)) for i in range(9)]; assert min(z)==0 and max(z)<=x['Rad'] and sum(a==0 for a in z)==2
                assert dot(x['h'],z)==1 and all(dot(v,z)==0 for v in x['R'])
        print('every target polygon lies in its block with 9 sides (exact); max |vertex| %.3g'%max(abs(c) for x in Cs for i in range(9) for c in solve([x['U'][i],x['U'][(i+1)%9]],[1,1])))
