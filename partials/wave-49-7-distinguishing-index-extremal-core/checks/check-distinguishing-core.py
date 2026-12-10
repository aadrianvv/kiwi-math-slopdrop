"""Finite witness check for at most 5 exterior vertices of min degree 2."""
from itertools import product, permutations, combinations
from random import Random
rng=Random(31081)
from collections import Counter

def partitions(k):
    if k==0: yield ()
    else:
        for v in partitions(k-1):
            for i in range(1+max(v,default=-1)+1):
                yield v+(i,)

def representative_graphs(n):
    E=list(combinations(range(n),2)); index={e:i for i,e in enumerate(E)}
    perms=[]
    for p in permutations(range(n)):
        perms.append((p,tuple(index[tuple(sorted((p[u],p[v])))] for u,v in E)))
    for m in range(1<<len(E)):
        js=[j for j in range(len(E)) if (m>>j)&1]
        images=[(p,sum(1<<r[j] for j in js)) for p,r in perms]
        if m==min(a for _,a in images): yield [E[j] for j in js],[p for p,a in images if m==a]

def low_test(n,e,perm_list):
    adj=[set() for _ in range(n)]
    for a,b in e: adj[a].add(b); adj[b].add(a)
    C=[]
    rem=set(range(n))
    while rem:
        ss={min(rem)}
        while (t:=set.union(*(adj[i] for i in ss))|ss)!=ss: ss=t
        C.append(ss);rem-=ss
    identity=tuple(range(n))
    perms_=[p for p in perm_list if p!=identity]
    ie={a:i for i,a in enumerate(e)}
    perms_=[(p,tuple(ie[tuple(sorted((p[a],p[b])))] for a,b in e)) for p in perms_]
    cnt=Counter()
    for part in partitions(n):
        Q=[(p,f) for p,f in perms_ if all(part[i]==part[p[i]] for i in range(n))]
        k=max(part)+1
        lb=[max(max(0,2-len(adj[i])) for i in range(n) if part[i]==j) for j in range(k)]
        for dims in product(*(range(ell,4) for ell in lb)):
            if dims.count(0)>1: continue
            t=[dims[x] for x in part]
            if any(not any(t[i] for i in ss) for ss in C): continue
            cnt["cases"]+=1
            if not Q: continue
            # One tuple of bits per vertex gives its colours to the fixed anchors.
            # Equality tests only concern vertices in the same class, so their
            # neighbour sets and chosen anchor order agree.
            sizes=[1<<x for x in t]+[2]*len(e)
            def works(x):
                return not any(all(x[i]==x[p[i]] for i in range(n))
                    and all(x[n+i]==x[n+f[i]] for i in range(len(e))) for p,f in Q)
            if any(works([rng.randrange(b) for b in sizes]) for _ in range(32)): continue
            if any(works(x) for x in product(*(range(b) for b in sizes))): continue
            cnt["bad"]+=1
            print("obstruction",n,e,part,dims,flush=True)
            assert n==5 and not e and k==1 and dims==(2,)
    return cnt

if __name__=='__main__':
    A=Counter()
    num_graphs=[]
    for n in range(1,6):
        reps=list(representative_graphs(n)); num_graphs.append(len(reps))
        for e,P in reps: A.update(low_test(n,e,P))
    assert num_graphs==[1,2,4,11,34],num_graphs
    assert A=={'cases':103085,'bad':1},A
    print('Independent exhaustive quotient:',num_graphs,A)
