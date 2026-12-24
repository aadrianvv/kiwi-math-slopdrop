from collections import Counter
from itertools import combinations as choose
from functools import lru_cache as memo

def check(h,n):
    f=n+1
    I=frozenset(range(1,f))
    @memo(None)
    def park(K,U):
        if not K:return [(U,(),())]
        i=K[0]
        l=max((s for s in U if s<i),default=0)
        r=min((s for s in U if s>i),default=f)
        v=[]
        for j,t in ((l,(i,r)),(r,(l,i))):
            if j in U:
                for W,p,q in park(K[1:],U-{j}):
                    v.append((W,(t,)+p,((l,r),)+q))
        return v
    def terms(M,P,Q,a):
        out=Counter()
        pair=frozenset(M)|frozenset(i+1 for i in M)
        for mask in range(2**n):
            S=frozenset(i for i in I if (mask>>(i-1))&1)
            if any((i in S)==(i+1 in S) for i in M):continue
            T=I-S
            if (P&S)-pair or (Q&T)-pair:continue
            red=park(tuple(sorted(P-S)),S-P)
            blue=park(tuple(sorted(Q-T)),T-Q)
            for W,p,q in red:
                for Z,u,v in blue:
                    for b in range(a+1):
                        if b>len(W) or a-b>len(Z):continue
                        end=tuple((0,i) if j<b else (i,f) for j,i in enumerate(sorted(W)))
                        end+=tuple((0,i) if j<a-b else (i,f) for j,i in enumerate(sorted(Z)))
                        fact=Counter(p+u)
                        fact.subtract(q+v+end)
                        out[tuple(sorted((z,e) for z,e in fact.items() if e))]+=1
        return out
    def polynomial(D):
        low={}
        for F,c in D.items():
            if c:
                for z,e in F:low[z]=min(low.get(z,0),e)
        ans={}
        for F,c in D.items():
            if not c:continue
            q={0:c}
            now=dict(F)
            for z in low:
                for t in range(now.get(z,0)-low[z]):
                    l,r=z
                    p={}
                    for i in range(l,r):
                        e=1<<(8*i)
                        for j,h0 in q.items():p[j+e]=p.get(j+e,0)+h0
                    q=p
            for j,h0 in q.items():ans[j]=ans.get(j,0)+h0
        return [v for v in ans.values() if v],-sum(low.values())-h
    counts=[0]*8
    for m in range(0,h+1):
        for M in choose(range(1,n),m):
            if any(i+1 in M for i in M):continue
            paired=frozenset(M)|frozenset(i+1 for i in M)
            for K in map(frozenset,choose(I,n-h)):
                if len(K-paired)>h-m:continue
                for a in range(h//2+1):
                    D=terms(M,K,frozenset(),a)
                    if not D:continue
                    for i in range(1,len(K)):
                        for P in map(frozenset,choose(K,i)):
                            if min(K) not in P:continue
                            Q=K-P
                            E=terms(M,P,Q,a)
                            E.subtract(D)
                            vals,deg=polynomial(E)
                            counts[0]+=1
                            counts[1]+=bool(vals)
                            counts[2]+=len(vals)
                            counts[3]+=sum(vals)
                            counts[4]=max(counts[4],max(vals,default=0))
                            counts[5]=min(counts[5],min(vals,default=0))
                            counts[6]=max(counts[6],deg)
                            if min(vals,default=0)<0:
                                if not counts[7]:print("negative",n,M,K,P,Q,a,deg,min(vals))
                                counts[7]+=1
    print(n,counts,flush=True)
    assert counts[7]==0
for n in range(4,7):check(2,n)
