"""Exact small checks: word model, Lemma 2.3 case list, Claims 1 and 2, (4), the counting of classes, Section 4 arithmetic."""
import itertools, random
from fractions import Fraction as F
from math import floor, ceil
import warnings; warnings.filterwarnings("ignore")
import networkx as nx
rnd=random.Random(12345)
# ---------- 1. word model
def G(W):
    g=nx.Graph(); g.add_nodes_from(range(len(W)))
    g.add_edges_from((i,j) for i in range(len(W)) for j in range(i+1,len(W)) if W[i]==W[j]+1); return g
def inv(p):
    g=nx.Graph(); g.add_nodes_from(range(len(p)))
    g.add_edges_from((i,j) for i in range(len(p)) for j in range(i+1,len(p)) if p[i]>p[j]); return g
class Cls:
    def __init__(s): s.d={}
    def add(s,g):
        k=(g.number_of_edges(),nx.weisfeiler_lehman_graph_hash(g,iterations=4))
        for h in s.d.setdefault(k,[]):
            if nx.is_isomorphic(g,h): return
        s.d[k].append(g)
    def has(s,g): return any(nx.is_isomorphic(g,h) for h in s.d.get((g.number_of_edges(),nx.weisfeiler_lehman_graph_hash(g,iterations=4)),[]))
    def n(s): return sum(map(len,s.d.values()))
    def all(s): return [g for v in s.d.values() for g in v]
for n in range(1,8):
    A=Cls(); B=Cls()
    for p in itertools.permutations(range(n)):
        if not any(p[i]>p[j]>p[k] for i,j,k in itertools.combinations(range(n),3)): A.add(inv(p))
    k=n//2+1; seen=set()
    for W in itertools.product(range(k),repeat=n):
        e=tuple((i,j) for i in range(n) for j in range(i+1,n) if W[i]==W[j]+1)
        if e not in seen: seen.add(e); B.add(G(W))
        W2=[-x for x in reversed(W)]
        assert all((W[i]==W[j]+1)==(W2[n-1-j]==W2[n-1-i]+1) for i in range(n) for j in range(i+1,n))
    assert A.n()==B.n() and all(B.has(g) for g in A.all())
    print('n=%d  bipartite permutation graphs (from 321-avoiders) = %d = graphs of words with floor(n/2)+1 letters; reversal ok'%(n,A.n()))
# ---------- 2. Lemma 2.3: enumerate all host rows and test acyclicity (longest-path free, so all host orders are covered)
def cases_fast(step):
    # rows of a', b', y within distance 4 suffice (y~b, y~a' or b~b', a~a')
    e=5; nm=(['y'] if step==1 else [])+['a','b','a+',"a'","b'","a'+"]
    pr={'y':e+2,'a':e,'b':e+1,'a+':e,"a'":e+step,"b'":e+step+1,"a'+":e+step}; out=set()
    for ra in range(-9,10):
        for rb in (ra-1,ra+1):
            for ry in (range(-9,10) if step==1 else [None]):
                R={'a':0,'b':1,'a+':0,"a'":ra,"b'":rb,"a'+":ra,'y':ry}; g=nx.DiGraph(); ok=True
                for i,x in enumerate(nm):
                    for y in nm[i+1:]:
                        ad=pr[x]==pr[y]+1; d=R[x]-R[y]
                        if ad and abs(d)!=1: ok=False
                        if abs(d)==1:
                            hi,lo=(x,y) if d==1 else (y,x); g.add_edge(*((hi,lo) if ad else (lo,hi)))
                if ok and nx.is_directed_acyclic_graph(g):
                    out.add(('+' if rb>ra else '-',ra-step,nx.has_path(g,'a',"a'")))
    return out
for st,name in ((1,'up'),(-1,'down')):
    c=cases_fast(st); print('Lemma 2.3',name,'step: surviving (type, offset change, a before a\' forced):',sorted(c))
    assert {(t,o) for t,o,_ in c}=={('+',0),('+',2)} and all(f for t,o,f in c if o==0)
# ---------- 3. geometry (4) and the count of classes per row
for _ in range(3000):
    l=rnd.randint(2,9); d=rnd.randint(1,9); K=rnd.randint(2,7); L=K*(l+d)+d; q=rnd.randint(-5,5)
    b=[d+j*(l+d) for j in range(K)]; E=[range(q*d+x,q*d+x+l+d) for x in b]
    R=[r for e in E for r in e]; assert R==list(range(q*d+d,q*d+L))
    for sg in range(d):
        s=q*d+sg
        assert all(set(range(s+x,s+x+l))<=set(e) for x,e in zip(b,E)) and set(R)<=set(range(s,s+L))
    r=rnd.randint(-20,20); assert F(sum(1 for Q in range(-200,200) if Q*d+d<=r<Q*d+L))<=F(L,d)
print('window geometry and class count: ok')
# ---------- 4. Claims 1 and 2, exactly, on arbitrary small hosts (arbitrary clock position, real X)
def T(W,u,s,t):
    for x in u:
        t+=1
        while t<=len(W) and W[t-1]!=x+s: t+=1
        if t>len(W): return None
    return t
def host(kind,lo,hi,N):
    if kind==0: return [rnd.randint(lo,hi) for _ in range(N)]
    if kind==1: return [lo+i%(hi-lo+1) for i in range(N)]
    if kind==2: return [hi-i%(hi-lo+1) for i in range(N)]
    W=[]
    while len(W)<N:
        a=rnd.randint(lo,hi-1); W+= [a,a+1]*rnd.randint(1,12)
    return W[:N]
def walk(u,ld,js,as_,K):
    w=[0]; cur=0
    for j,a in zip(js,as_):
        b=ld[1]+j*(ld[0]+ld[1])
        while abs(cur-b)>0:
            cur+=1 if b>cur else -1
            if cur!=b: w.append(cur)
        if len(w)==0: w=[]
        w+=[x+b for x in u]*a; cur=b+u[-1]
    while cur!=1: cur+=1 if cur<1 else -1; w.append(cur)
    return w
c1=c2=tight=0
for it in range(4000):
    u=[0,1]*rnd.randint(1,2); l=2; d=rnd.randint(1,3); K=rnd.randint(2,4); A=rnd.randint(2,K); L=K*(l+d)+d
    W=host(it%4,0,L+2,rnd.randint(20,260)); N=len(W)
    # largest X valid in (2) for this host
    X=min([ sum(1 for z in W[t:e] if s<=z<s+l) for s in range(-1,L+3) for t in range(0,N+1,max(1,N//25)) for e in [T(W,u,s,t)] if e is not None] or [len(u)])
    X=min(X,len(u))  # len(u) is proved for every t; keep the rigorous value
    q=rnd.randint(-1,3); t0=rnd.randint(0,N); R=range(q*d+d,q*d+L); B=K*A*X
    # Claim 2 holds for any real X>0, so also test a random rational X
    X2=F(rnd.randint(1,40),rnd.randint(1,9)); tot=F(0)
    def adv(t,j,a,X=X):
        lo=q*d+d+j*(l+d); c=0
        for tau in range(t+1,N+1):
            if lo<=W[tau-1]<lo+l+d:
                c+=1
                if c>=a*X: return tau
        return None
    for j in range(K):
        for a in range(1,A+1):
            e=adv(t0,j,a,X2); tot+= K*A*X2 if e is None else min(K*A*X2,sum(1 for z in W[t0:e] if z in R))
    assert tot/(K*A)>=F(K*A*X2,2)
    tot=F(0)
    for j in range(K):
        for a in range(1,A+1):
            e=adv(t0,j,a); tot+= B if e is None else min(B,sum(1 for z in W[t0:e] if z in R))
    assert tot/(K*A)>=F(B,2),(W,t0,q); c2+=1; tight+= tot/(K*A)==F(B,2)
    m=rnd.randint(1,3); js=[rnd.randrange(K) for _ in range(m)]; as_=[rnd.randint(1,A) for _ in range(m)]
    w=walk(u,(l,d),js,as_,K)
    assert w[0]==0 and w[-1]==1 and all(abs(x-y)==1 for x,y in zip(w,w[1:])) and 0<=min(w) and max(w)<L
    assert len(w)<=len(u)*sum(as_)+(m+1)*L
    tau=t0
    for j,a in zip(js,as_):
        tau=adv(tau,j,a) if tau is not None else None
    for s in range(q*d,q*d+d):
        e=T(W,w,s,t0)
        if e is not None: assert tau is not None and e>=tau; c1+=1
print('Claim 2 exact on %d (host,time,class) triples, equality in %d; Claim 1 on %d finite cases; walks join correctly'%(c2,tight,c1))
# ---------- 5. Section 4 arithmetic
import sympy as sp
e=sp.symbols('e'); D=sp.expand((1+e)*(1+2*e)*(1+6*e+e**2)); print('D =',D); print('(1-11e)D =',sp.expand((1-11*e)*D))
a_=sp.symbols('A'); Lam=(1+1/a_)*(a_+1)/2+2
assert sp.simplify(2*Lam/a_-(1+6/a_+1/a_**2))==0
from mpmath import mp, mpf, log, exp, floor as mfl, ceil as mcl
mp.dps=60; C=mpf(10)**7
def f7(a): return (a**2/(7*(6*log(a)+2)**6), (a/2)/(6*log(a)+2), 3*a-log(1+80*a*exp(2*a)), (a-1)-log(8*a**6*(a+1)))
print('(7) at C: ratios >=1 and differences >=0:',[mp.nstr(x,8) for x in f7(C)])
for k in range(7,400,3): assert f7(mpf(10)**k)[0]>=1 and f7(mpf(10)**k)[1]>=1 and f7(mpf(10)**k)[2]>0 and f7(mpf(10)**k)[3]>0
# replay the recursion in logarithms; n = exp(a0), K and delta treated by their worst case real bounds
for a0 in (mpf(10)**7, mpf(10)**9, exp(mpf(2)*10**6), exp(mpf(10)**8)):
    # ln n = a0 ; track ln x_i, bounds on ell_i
    lx=[mpf(a0)]; a=[mpf(a0)]; kap=mpf(1)/2; lx.append(6*log(a[0])+log(mpf(2)))   # worst x_1 = 2 a0^6
    i=1; steps=0
    while a[i-1]>=C:
        ai=mcl(lx[i]); A=a[i-1]; eps=1/A; Lam=(1+eps)*(A+1)/2+2
        assert ai<=6*log(A)+2 and ai<=A/2 and A/2<=Lam<=A
        lV=lx[i]-log(Lam)-6*log(ai); assert lV>=log(7)+3*log(A)
        for lxi in (6*log(A),6*log(A)+log(mpf(2))):   # both ends of (I2)
            assert lx[i-1]-lxi>=log(4*(A+1))           # gives K>=a
            ai2=mcl(lxi); V=lxi-log(Lam)-6*log(ai2); assert exp(V)-1>=6*A**3 if V<700 else True
        assert log(1+80*A*exp(2*lx[i-1]))<3*A
        r=mpf(1)/2 if i==1 else 2*eps
        kap*= (1-2*eps)/((1+eps)*(1+r)*(1+6*eps+eps**2)); assert kap>=mpf(1)/10
        a.append(ai); lx.append(6*log(ai)+log(mpf(2))); i+=1; steps+=1
    assert lx[i-1]<=C and i>=2
    print('ln n =',mp.nstr(a0,5),'steps',steps,'final kappa',mp.nstr(kap,8),'ln(n^2/(h*l)) <=',mp.nstr(lx[i]+lx[i-1]+log(2),8))
