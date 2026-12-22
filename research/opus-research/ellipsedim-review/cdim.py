"""Convex dimensions (Edelman-Saks: width of the poset of meet-irreducible closed sets)
and test of the note's part (a).
usage: cdim.py geoms6.txt [samples]
geoms6.txt: 64-bit masks of all six-point convex geometries (ellipse6-review/enumerate.cpp).
Needs numpy."""
import sys, random
from collections import Counter
import numpy as np


def meet_irr(closed, n):
    cs=set(closed)
    return [c for c in closed if c!=(1<<n)-1 and
            sum(1 for x in range(n) if not c>>x&1 and (c|1<<x) in cs)==1]
def matching(M):
    adj=[[j for j,b in enumerate(M) if a!=b and a&b==a] for a in M]; mt={}
    def aug(i,seen):
        for j in adj[i]:
            if j not in seen:
                seen.add(j)
                if j not in mt or aug(mt[j],seen): mt[j]=i; return True
        return False
    for i in range(len(M)): aug(i,set())
    return mt
def cdim(closed,n):
    M=meet_irr(closed,n); return len(M)-len(matching(M))
def orders(closed,n):
    """a minimum family of total orders generating the geometry (each is a maximal chain)"""
    cs=set(closed); M=meet_irr(closed,n); mt=matching(M)
    nxt={i:j for j,i in mt.items()}; out=[]
    for i in range(len(M)):
        if i in mt: continue
        chain=[M[i]]
        while i in nxt: i=nxt[i]; chain.append(M[i])
        chain.append((1<<n)-1); cur=0; o=[]
        for t in chain:                       # refine to a maximal chain of closed sets
            while cur!=t:
                x=next(x for x in range(n) if t>>x&1 and not cur>>x&1 and (cur|1<<x) in cs)
                o.append(x); cur|=1<<x
        out.append(o)
    return out
def generated(ords,n):
    F={(1<<n)-1}
    for o in ords:
        p=0; pre=[0]
        for x in o: p|=1<<x; pre.append(p)
        F={a&b for a in F for b in pre}
    return F
def closed_of(mask): return [s for s in range(64) if mask>>s&1]

def ellipse_closed(ords,n,eps):
    """closed sets of the actual ellipses of the note's Section 2 (q=3), via lower sets
    between consecutive crossings of the support functions (floating point)."""
    rk=[{x:i for i,x in enumerate(o)} for o in ords]
    B=4.0; N=20000
    th=(np.arange(N)+0.5)*2*np.pi/N; u=np.stack([np.cos(th),np.sin(th)])
    V=[(np.cos(2*np.pi*i/3),np.sin(2*np.pi*i/3)) for i in range(3)]
    H=[]
    for x in range(n):
        A=np.zeros((2,2)); b=np.zeros(2)
        for i in range(3):                    # l_i = (1+2 u_i.u)/3
            w=B**rk[i][x]; v=np.array(V[i])
            A+=w*(np.eye(2)/9+4/9*np.outer(v,v)); b+=w*4/9*v
        Q=np.eye(2)+2*eps*A
        H.append(eps*(b@u)+np.sqrt(np.einsum('ik,ij,jk->k',u,Q,u)))
    H=np.array(H); F={(1<<n)-1}
    idx=np.unique(np.argsort(H,axis=0).T,axis=0)
    gens=set()
    for o in idx:
        p=0
        for x in o: p|=1<<int(x); gens.add(p)
    F={0,(1<<n)-1}; stack=list(gens)
    for g in stack: F|={g&f for f in F}|{g}
    return F
if __name__=="__main__":
    # the seven-point geometry of ellipse6: 0..5 plus z=6
    seven=[s for s in range(128) if s>>6&1 or bin(s).count('1')<=3]
    print("seven-point geometry: closed sets",len(seven),"meet-irreducibles",len(meet_irr(seven,7)),"convex dimension",cdim(seven,7))
    masks=[int(l) for l in open(sys.argv[1])]
    D=Counter(); low=[]
    for m in masks:
        c=closed_of(m); d=cdim(c,6); D[d]+=1
        if d<=3: low.append(m)
    print("six points, number of classes by convex dimension:",dict(sorted(D.items())),"total",sum(D.values()))
    k=int(sys.argv[2]) if len(sys.argv)>2 else 300
    random.seed(1); bad=0; bad2=0
    for m in random.sample(low,min(k,len(low))):
        c=closed_of(m); o=orders(c,6)
        if generated(o,6)!=set(c) or len(o)!=cdim(c,6): bad+=1
        while len(o)<3: o.append(o[0])
        if ellipse_closed(o,6,1e-6)!=set(c): bad2+=1
    print("convex dimension <=3, sample",min(k,len(low)),": orders wrong",bad,"; ellipses of the note give another geometry",bad2)
