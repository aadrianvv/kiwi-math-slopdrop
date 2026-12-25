# Exact (Fraction) P(Gamma;B) and 1/cap_f for the adversarial families (i)-(iv).
# Trees are nested tuples; targets are sets of words over {0..b-1}, uniform labels.
import sys, random
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
def tree(ch,n,v=()):
    return () if len(v)==n else tuple(tree(ch,n,v+(i,)) for i in range(ch(v)))
def pref(B,n): return [frozenset(x[:k] for x in B) for k in range(n+1)]
def gauge(B,b,n): return [F(b**k,len(p)) for k,p in enumerate(pref(B,n))]
def minE(T,f,k=0):
    # minimal energy of a probability measure on the leaves below T (series-parallel)
    if not T: return f[k]
    c=F(0)
    for s in T:
        e=minE(s,f,k+1)-f[k]
        if e==0: return f[k]
        c+=1/e
    return f[k]+1/c
def prob(T,B,b,n):
    p=pref(B,n)
    @lru_cache(None)
    def h(t,y):
        if len(y)==n: return F(1)
        q=F(1)
        for s in t:
            q*=1-sum((h(s,y+(a,)) for a in range(b) if y+(a,) in p[len(y)+1]),F(0))/b
        return 1-q
    return h(T,())
def rep(name,T,B,b,n):
    P=prob(T,B,b,n); M=minE(T,gauge(B,b,n)); r=float(P*M)
    print(f"{name:58s} P={float(P):.5f} 1/cap={float(M):.5f} ratio={r:.5f}",flush=True); return r
def addr(ch,n):
    L=[()]
    for _ in range(n): L=[v+(i,) for v in L for i in range(ch(v))]
    return L
best=0
if __name__=="__main__":
    out=[]
    # (i) repetition target
    for b in (2,3):
        for h in (1,2,3):
            n=2*h; B=[x+x for x in product(range(b),repeat=h)]
            for m1 in (1,2,3,4):
                for m2 in (1,2,4,8):
                    if (m1*m2)**h>5000: continue
                    ch=lambda v:m1 if len(v)<h else m2
                    out.append(rep(f"(i) b={b} n={n} children {m1} then {m2}",tree(ch,n),B,b,n))
    for h in (1,):  # two-scale: x = w w w w
        B=[x*4 for x in product(range(2),repeat=h)]
        for m in ((2,2,2,2),(1,2,2,4),(1,1,4,4),(3,2,2,2)): out.append(rep(f"(i) 4-fold repetition children {m}",tree(lambda v:m[len(v)],4),B,2,4))
    # (ii)/(iii) lock and key: first label a decides the levels at which the word is free
    for b in (2,3,4):
        n=4
        for swap in (0,1):
            def ok(x):
                early=(x[0]%2==0)
                return (x[1]==x[2]==0) if early else (x[3]==0 and x[2]==0)
            B=[x for x in product(range(b),repeat=n) if ok(x)]
            def ch(v):
                k=len(v)
                if k==0: return 2
                e=(v[0]==swap)
                return (b if e else 1) if k in (1,2) else (1 if e else b*b)
            out.append(rep(f"(iii) lock-key b={b} swap={swap}",tree(ch,n),B,b,n))
    # (iv) address targets, Gamma' versus Gamma
    def thinL(v): return 1 if v and v[0]==0 else 3
    def thinR(v): return 1 if v and v[0]!=0 else 3
    def three1(v):                      # 3-1 tree
        k=len(v); idx=0
        for a in v: idx=3*idx+a
        return 3 if (k==0 or (idx>=(3**k)//2)) else 1
    reg=lambda v:3 if len(v)%2==0 else 1
    reg2=lambda v:2
    fam=dict(thinL=thinL,thinR=thinR,three1=three1,altern=reg,binary=reg2)
    for n in (3,4,5):
        for a in fam:
            for c in fam: out.append(rep(f"(iv) n={n} Gamma={a} Gamma'={c}",tree(fam[a],n),addr(fam[c],n),3,n))
    # random irregular pairs, n=4..6, b=2,3
    rnd=random.Random(5); top=[]
    for it in range(1500):
        n=rnd.choice((3,4,5)); b=rnd.choice((2,3)); 
        def mk(mx):
            d={}
            def ch(v):
                if v not in d: d[v]=rnd.choice(range(1,mx+1)) if rnd.random()<.6 else 1
                return d[v]
            return ch
        T=tree(mk(4),n); c2=mk(b); L=addr(c2,n)
        P=prob(T,L,b,n); top.append(float(P*minE(T,gauge(L,b,n))))
    print("random pairs: 1500, max ratio",max(top),"min",min(top)); out+=top
    print("LARGEST",max(out))
