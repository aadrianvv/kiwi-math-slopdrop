# Instantiates every step of the proof of Theorem B (float64) on explicit trees: Lemma 1 (first witness), (3), Lemma 2, Lemma 3, (5), (6), Theorem B.
# Gamma: PG[k] = parents of the level-k vertices (depth-first order); target cells: PT[k], W[k] = conditional label probability of a cell.
import numpy as np, sys
np.seterr(all='ignore')
def agg(p,x,n):                       # sum rows of x by parent
    o=np.zeros((n,)+x.shape[1:]); np.add.at(o,p,x); return o
class Inst:
    def __init__(s,PG,PT,W):
        s.PG=[None]+[np.array(p,int) for p in PG]; s.PT=[None]+[np.array(p,int) for p in PT]; s.W=[None]+[np.array(w,float) for w in W]
        s.N=len(PG); s.g=[1]+[len(p) for p in PG]; s.t=[1]+[len(p) for p in PT]; s.lam=[np.ones(1)]
        for k in range(1,s.N+1): s.lam.append(s.lam[-1][s.PT[k]]*s.W[k])
        s.p=[l.sum() for l in s.lam]
    def down(s,k,x): return agg(s.PT[k],(x*s.W[k]).T,s.t[k-1]).T     # integrate out label k
    def witness(s):                   # density h_w(y) of the first witness, and P
        N=s.N; h=np.ones((s.g[N],s.t[N])); S=[None]*(N+1)
        for k in range(N,0,-1):
            S[k]=s.down(k,h); l=np.log1p(-np.minimum(S[k],1)); h=-np.expm1(agg(s.PG[k],l,s.g[k-1]))
        P=h[0,0]; F=np.ones((1,1))
        for k in range(1,N+1):
            q=1-np.minimum(S[k],1); before=np.ones_like(q)
            for c in range(1,s.g[k]):
                if s.PG[k][c]==s.PG[k][c-1]: before[c]=before[c-1]*q[c-1]
            F=(F[s.PG[k]]*before)[:,s.PT[k]]
        return F,P
    def run(s,hN):
        N=s.N; H=[None]*(N+1); Hm=[None]*(N+1); H[N]=hN
        for k in range(N,0,-1): Hm[k]=s.down(k,H[k]); H[k-1]=agg(s.PG[k],Hm[k],s.g[k-1])   # Hm[k]: vertex level k, labels k-1
        m=H[0][0,0]; lam,p=s.lam,s.p
        nu=[(H[k]*lam[k]).sum(1) for k in range(N+1)]
        d=[None]*(N+1); a=[None]*(N+1); D=A=0
        for k in range(1,N+1):
            d[k]=H[k-1][s.PG[k]]-Hm[k]; a[k]=np.where(Hm[k]>0,s.down(k,H[k]**2)/np.where(Hm[k]>0,Hm[k],1)-Hm[k],0)
            D+=(Hm[k]*d[k]*lam[k-1]).sum(); A+=(Hm[k]*a[k]*lam[k-1]).sum()
        J=D+(H[N]**2*lam[N]).sum(); E=m*m+sum((1/p[k]-1/p[k-1])*(nu[k]**2).sum() for k in range(1,N+1))
        assert abs(J-(m*m+A))<1e-7*J, (J,m*m+A)
        L2=L3=L6=0; rhs5=m*m
        for k in range(N+1):
            hv=H[k]; pos=hv>0; q=[pos*1.0]; good=pos.copy(); base=hv; av=np.arange(s.g[k]); ay=np.arange(s.t[k])
            for i in range(k+1,N+1):
                b0=base[s.PG[i]]; gm=good[s.PG[i]]&(Hm[i]>=.75*b0)&(Hm[i]<=1.25*b0)
                base=b0[:,s.PT[i]]; good=gm[:,s.PT[i]]&(H[i]>=.75*base)&(H[i]<=1.25*base); av=av[s.PG[i]]; ay=ay[s.PT[i]]
                x=np.where(good,H[i],0)*(lam[i]/lam[k][ay]); q.append(np.where(pos,agg(ay,agg(av,x,s.g[k]).T,s.t[k]).T/np.where(pos,hv,1),0))
            def cost(j,term):          # E[sum_{i=k}^{j-1}(d+a) + term*H_N | F_k]
                Rr=(np.zeros_like(H[j]) if not term else H[N])
                for i in range(j,k,-1):
                    num=s.down(i,H[i]*Rr)+Hm[i]*(d[i]+a[i]); Rr=agg(s.PG[i],num,s.g[i-1]); Rr=np.where(H[i-1]>0,Rr/np.where(H[i-1]>0,H[i-1],1),0)
                return Rr
            for j in range(k+1,N+1):
                c=cost(j,False); L2=max(L2,((q[j-k]*lam[k]).sum(1)/(1.25*p[j])).max())
                lhs=hv*(1-q[j-k]); ok=pos&(lhs>1e-9*hv); 
                if ok.any(): L3=max(L3,(lhs[ok]/np.maximum(c[ok],1e-300)).max())
            n=np.zeros_like(hv); mm=0; jn=[k]
            while True:
                mm+=1; js=[j for j in range(k,N+1) if p[j]<=2.0**-mm*p[k]]
                if not js: jn.append(None); break
                jn.append(js[0]); n=np.where(pos&(q[js[0]-k]>=.5),mm,n)
            if k: rhs5+=9*(1-p[k]/p[k-1])*(hv*hv*2.0**(-n/2)*lam[k]).sum()
            for v in range(len(jn)-1):
                sel=pos&(n==v)
                if sel.any():
                    j=jn[v+1]; c=cost(N,True) if j is None else cost(j,False); L6=max(L6,(hv[sel]/c[sel]).max())
        return dict(EJ=E/J,L2=L2,L3=L3,L6=L6,five=E/rhs5,PJ=J/m)
# ---- instances
def spine(L,eps,al,M,wd):
    "lock-and-key spine; returns instance and the hand-made theta density"
    N=L+1; PG=[];PT=[];W=[]; # vertices at level k: spine first, then M copies of each older side
    G=[('s',)]; T=[('y',)]; th={}
    lv=[G]; lt=[T]
    for k in range(1,N+1):
        g=[];pg=[]
        for i,v in enumerate(lv[-1]):
            if v[0]=='s':
                g.append(('s',)); pg.append(i)
                if k<=L: g+= [('c',k,m) for m in range(M)]; pg+=[i]*M
            else: g.append(v); pg.append(i)
        t=[];pt=[];w=[]
        for i,y in enumerate(lt[-1]):
            if y[0]=='y':
                t.append(('y',)); pt.append(i); w.append(1-al if k<=L-1 else 1.)
                if k<=L-1: t.append(('z',k)); pt.append(i); w.append(al)
            else: t.append(y); pt.append(i); w.append(wd if k==y[1]+1 else 1.)
        lv.append(g);lt.append(t);PG.append(pg);PT.append(pt);W.append(w)
    I=Inst(PG,PT,W); h=np.zeros((I.g[N],I.t[N])); iy={y:i for i,y in enumerate(lt[N])}
    for i,v in enumerate(lv[N]):
        if v[0]=='s': h[i,iy[('y',)]]=(1-eps)**L/I.lam[N][iy[('y',)]]
        else:
            k=v[1]; c=iy[('y',)] if k==1 else iy[('z',k-1)]; h[i,c]=(1-eps)**(k-1)*eps/M/I.lam[N][c]
    return I,h
def fromwords(T,B,b,n):
    import families as F
    pr=[sorted(p) for p in F.pref(B,n)]; PT=[];W=[]
    for k in range(1,n+1): ix={y:i for i,y in enumerate(pr[k-1])}; PT.append([ix[y[:-1]] for y in pr[k]]); W.append([1/b]*len(pr[k]))
    lev=[T];PG=[]
    for k in range(n): nx=[];pg=[]; [ (nx.append(c),pg.append(i)) for i,t in enumerate(lev) for c in t]; lev=nx; PG.append(pg)
    return Inst(PG,PT,W)
if __name__=="__main__":
    import random; from itertools import product
    sys.path.insert(0,'/home/user/kiwi-math-slopdrop/research/opus-research/pemantle-review2'); import families as F
    fmt=lambda r:' '.join(f"{k}={v:.4f}" for k,v in r.items()); worst={}
    def rec(name,r,show=True):
        if show: print(f"{name:52s}",fmt(r),flush=True)
        for k,v in r.items(): worst[k]=max(worst.get(k,0),v)
    print("columns: E/J (thm 41000) | Lemma2 lhs/rhs (<=1) | Lemma3 needed C1 (<=400) | (6) needed const (<=800) | (5) lhs/rhs (<=1) | J/mass (<=2 for witness)")
    for L,e,a in ((5,.2,.3),(10,.15,.27),(20,.13,.234),(30,.11,.21)):
        I,h=spine(L,e,a,60,.05); rec(f"spine theta L={L} M=60 w=.05",I.run(h)); hw,P=I.witness(); r=I.run(hw); rec(f"spine first witness L={L} P={P:.3f}",r)
        I,h=spine(L,e,a,2,.5); hw,P=I.witness(); rec(f"thin spine first witness L={L} P={P:.3f}",I.run(hw))
    for b in (2,3):
        for hh in (2,3):
            n=2*hh; B=[x+x for x in product(range(b),repeat=hh)]
            for m1,m2 in ((1,4),(2,2),(2,3)):
                I=fromwords(F.tree(lambda v:m1 if len(v)<hh else m2,n),B,b,n); hw,P=I.witness(); rec(f"(i) b={b} n={n} ch {m1},{m2} P={P:.3f}",I.run(hw))
    rnd=random.Random(11); three=lambda v:3 if (not v or sum(a*3**(len(v)-1-i) for i,a in enumerate(v))>=3**len(v)//2) else 1
    for A,Bn,ga,gb in (("three1","binary",three,lambda v:2),("binary","three1",lambda v:2,three),("three1","three1",three,three)):
        I=fromwords(F.tree(ga,6),F.addr(gb,6),3,6); hw,P=I.witness(); rec(f"(iv) n=6 {A} vs {Bn} P={P:.3f}",I.run(hw))
    for it in range(400):
        n=rnd.choice((3,4,5,6)); b=rnd.choice((2,3))
        def mk(mx):
            dd={}
            def ch(v):
                if v not in dd: dd[v]=rnd.choice(range(1,mx+1)) if rnd.random()<.6 else 1
                return dd[v]
            return ch
        I=fromwords(F.tree(mk(3),n),F.addr(mk(b),n),b,n); hw,P=I.witness(); rec("",I.run(hw),False)
        r=I.run(hw*np.exp(np.random.default_rng(it).normal(size=hw.shape)*3)); r.pop('PJ'); rec("",r,False)
    print("WORST over all (400 random witness laws, 400 random perturbed densities included):",fmt(worst))
