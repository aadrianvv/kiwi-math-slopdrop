from itertools import combinations, permutations
from collections import Counter
from math import comb, factorial

def exact(n):
    E=list(combinations(range(n),2)); ix={e:i for i,e in enumerate(E)}
    perms=[[1<<ix[tuple(sorted((p[i],p[j])))] for i,j in E]
           for p in permutations(range(n))]
    seen=set(); classes=Counter()
    for g in range(1<<len(E)):
        if g in seen: continue
        ii=[i for i in range(len(E)) if g>>i&1]
        seen.update(sum(p[i] for i in ii) for p in perms)
        comps=[{i} for i in range(n)]
        for idx in ii:
            i,j=E[idx]
            a,b=(next(c for c in comps if z in c) for z in (i,j))
            if a!=b: comps.remove(a); comps.remove(b); comps.append(a|b)
        classes[len(ii),len(comps),max(map(len,comps),default=0)] += 1
    return classes

raw={n:exact(n) for n in range(7)}
C=Counter({(n,m):v for n,T in raw.items() for (m,b,_),v in T.items() if b==1})
M=Counter({(0,0,0,0):1})
for (t,e),q in sorted(C.items()):
    J=Counter()
    for (n,m,b,a),v in M.items():
        for r in range((6-n)//t+1):
            J[n+t*r,m+e*r,b+r,max(a,t if r else 0)]+=v*comb(q+r-1,r)
    M=J
expected={(n,e,b,a):v for n,T in raw.items() for (e,b,a),v in T.items()}
assert dict(M)==expected

# Largest-component correction at k=0 and k=1; check every n,b,m in small atlas.
corrections=0
for n,T in raw.items():
    for m in range(comb(n,2)+1):
        for b in range(1,n+1):
            N=n-b+1
            assert T[m,b,N]==C[N,m]
            if N>=4 and b>=2:
                assert T[m,b,N-1]==C[N-1,m-1]
                corrections+=1
# Exact falling-product ratio, clearing denominators.
fall=lambda a,b: factorial(a)//factorial(a-b) if 0<=b<=a else 0
ratios=0
for N in range(5,22):
    M0=comb(N,2)
    for k in range(1,min(4,N-1)):
        F=M0-comb(N-k,2)
        for e in range(min(4,F)+1):
            for m in (M0//4,M0//2,3*M0//4):
                choose=comb(M0-F,m-e) if 0<=m-e<=M0-F else 0
                assert choose*fall(M0,F)==comb(M0,m)*fall(m,e)*fall(M0-m,F-e)
                ratios+=1
print(f"{sum(expected.values())} unlabelled graphs checked by canonical labelling and multiset counts; {corrections} correction strata; {ratios} exact ratio checks.")
