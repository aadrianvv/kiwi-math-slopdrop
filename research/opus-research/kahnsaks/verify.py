"""Checks for STATUS.md.  Run: python verify.py     (numpy, networkx)
A1 step relation (R_j) of Theorem A along a perfect elimination order (float), random chordal-type posets
A2 exact monotonicity for those posets, integer arithmetic
B1 explicit coupling of Lemma B: feasibility and entropy inequality, random + extreme laws
B2 exact 2^n Omega(3) <= 3^n Omega(2) on random posets
C  per-element ratio counterexample"""
import itertools, math, random
from fractions import Fraction as Fr
import numpy as np, networkx as nx
random.seed(1); rng=np.random.default_rng(1); log=math.log
def h(x): return 0. if x<=0 or x>=1 else -x*log(x)-(1-x)*log(1-x)
def H(m): return -sum(x*log(x) for x in m if x>0)
def count(n,edges,t,fixed={}):
    c=0; fr=[i for i in range(n) if i not in fixed]
    for vals in itertools.product(range(1,t+1),repeat=len(fr)):
        f=dict(fixed); f.update(zip(fr,vals)); c+=all(f[a]<=f[b] for a,b in edges)
    return c
def closure(n,E):
    G=nx.DiGraph(); G.add_nodes_from(range(n)); G.add_edges_from(E); return set(nx.transitive_closure(G).edges())
def cover(n,E):
    G=nx.DiGraph(); G.add_nodes_from(range(n)); G.add_edges_from(E); return set(nx.transitive_reduction(G).edges())
def randposet(n,p):
    o=list(range(n)); random.shuffle(o); return closure(n,[(o[i],o[j]) for i in range(n) for j in range(i+1,n) if random.random()<p])
def und(n,E): G=nx.Graph(); G.add_nodes_from(range(n)); G.add_edges_from(E); return G
def peo(G):
    G=G.copy(); out=[]
    while G:
        z=random.choice([v for v in G if all(G.has_edge(a,b) for a,b in itertools.combinations(G[v],2))]); out.append(z); G.remove_node(z)
    return out
def zeta(n,rel,T):
    dn=[0]*n
    for a,b in rel: dn[b]|=1<<a
    ids=[I for I in range(1<<n) if all((not I>>b&1) or (dn[b]&~I)==0 for b in range(n))]
    v={I:1 for I in ids}; r=[0,1]
    sub={I:[J for J in ids if J&~I==0] for I in ids}
    for _ in range(2,T+1): v={I:sum(v[J] for J in sub[I]) for I in ids}; r.append(v[(1<<n)-1])
    return r
# ---- A1/A2
worst=1e9; tested=0
while tested<60:
    n=random.choice([3,4,5]); R=randposet(n,random.choice([.25,.45])); C=cover(n,R)
    G=next((g for g in (C,R) if nx.is_chordal(und(n,g))),None)
    if G is None: continue
    tested+=1; order=peo(und(n,G))
    for t in (1,2,3):
        for j in range(1,n+1):
            Q=order[j:]
            for vals in itertools.product(range(1,t+2),repeat=len(Q)):
                x=dict(zip(Q,vals))
                if not all(x[a]<=x[b] for a,b in G if a in x and b in x): continue
                a=count(n,G,t+1,x); s=0
                for i in range(1,t+1):     # J = shared uniform cut, a compatible law
                    s+=count(n,G,t,{q:v-(v>i) for q,v in x.items()})**(-1/j)/t
                worst=min(worst,(t+1)/t*a**(-1/j)-s)
print("A1 min of RHS-LHS in (R_j) (should be >= -1e-12):",worst)
bad=k=0
while k<60:
    n=random.randint(6,10); R=randposet(n,random.choice([.1,.2,.3])); C=cover(n,R)
    if not any(nx.is_chordal(und(n,g)) for g in (C,R)): continue
    k+=1; w=zeta(n,R,9); bad+=any(w[t+1]*t**n>w[t]*(t+1)**n for t in range(1,9))
print("A2 violations:",bad)
# ---- B1: laws (a,b,c) on {1,2,3}
def coupling(m1,m2):
    swap=rev=False
    def tgt(a1,a2): return 'H' if max(a1,a2)>.5 else ('M' if a1+a2>=.5 else 'L')
    if tgt(m1[2],m2[2])=='H' and tgt(m1[0],m2[0])!='H': m1,m2=m1[::-1],m2[::-1]
    if m2[0]>m1[0]: m1,m2=m2,m1
    a1,_,c1=m1; a2,_,c2=m2
    A={'H':a1,'M':.5,'L':a1+a2}[tgt(a1,a2)]; B={'H':max(c1,c2),'M':.5,'L':c1+c2}[tgt(c1,c2)]
    if a2>.5: B=min(c1+c2,1-a2)
    al=a1+a2-A; ga=c1+c2-B; x13=min(a1-al,c2-ga); x31=min(a2-al,c1-ga)
    M=np.array([[al,a1-al-x13,x13],[a2-al-x31,1-A-B+x13+x31,c2-ga-x13],[x31,c1-ga-x31,ga]])
    return m1,m2,A,B,M
mn=9;neg=0;mar=0
def laws():
    for _ in range(200000): yield rng.dirichlet([rng.choice([.1,.5,1,5])]*3),rng.dirichlet([rng.choice([.1,.5,1,5])]*3)
    g=[(i/8,(8-i-k)/8,k/8) for i in range(9) for k in range(9-i)]
    yield from itertools.product(g,g)
for m1,m2 in laws():
    m1,m2,A,B,M=coupling(list(m1),list(m2)); neg=min(neg,M.min())
    mar=max(mar,np.abs(M.sum(1)-m1).max(),np.abs(M.sum(0)-m2).max())
    mn=min(mn,h(A)+h(B)+2*log(1.5)-H(m1)-H(m2))
print("B1 min slack",mn,"min entry",neg,"marginal error",mar)
bad=0
for _ in range(60):
    n=random.randint(5,11); w=zeta(n,randposet(n,random.choice([.05,.15,.3])),3); bad+=w[3]*2**n>w[2]*3**n
print("B2 violations:",bad)
# ---- C: y with a elements below and b above; E_t[f(y)-1]/t
def r(t,a,b):
    w=[k**a*(t+1-k)**b for k in range(1,t+1)]; return Fr(sum((k-1)*w[k-1] for k in range(1,t+1)),t*sum(w))
print("C a=20,b=30: E_3/3 > E_4/4 :", r(3,20,30)>r(4,20,30), float(r(3,20,30)),float(r(4,20,30)))
