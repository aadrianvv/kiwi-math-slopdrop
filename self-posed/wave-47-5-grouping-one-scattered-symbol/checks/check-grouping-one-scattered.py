"""Small exact grouping distances and restricted reduction witnesses."""
from itertools import permutations, product, combinations
from functools import cache
from collections import Counter, defaultdict, deque

@cache
def max_cycles(E):
    if not any(E):
        return 0
    a,b=divmod(next(i for i,v in enumerate(E) if v),3)
    best=-100
    for C in [(a,b)]+[(a,b,c) for c in range(3) if c not in (a,b)]:
        I=[3*u+v for u,v in zip(C,C[1:]+C[:1])]
        if all(E[i] for i in I):
            X=list(E)
            for i in I: X[i]-=1
            best=max(best, 1+max_cycles(tuple(X)))
    return best

def targets(s):
    C=Counter(s)
    for p in permutations(C):
        yield tuple(x for x in p for _ in range(C[x]))

def dist(s,t):
    E=[0]*9
    for a,b in zip(s,t):
        if a!=b: E[3*a+b]+=1
    return sum(E)-max_cycles(tuple(E))

nchecked=0
for n in range(1,8):
    states=defaultdict(list)
    for s in product(range(3),repeat=n):
        states[tuple(sorted(s))].append(s)
    for C,S in states.items():
        D={s:0 for s in targets(C)}
        Q=deque(D)
        while Q:
            w=Q.popleft()
            for i,j in combinations(range(n),2):
                if w[i]==w[j]:continue
                t=list(w);t[i],t[j]=t[j],t[i];t=tuple(t)
                if t not in D:D[t]=D[w]+1;Q.append(t)
        for s in S: assert min(dist(s,t) for t in targets(s))==D[s]; nchecked+=1

def instance(A,B):
    T=sum(A); L=T+1; H=T+L
    stage=[i for i,a in enumerate(A,1) for _ in range(a)]
    s=stage+[0]*L+[-1]*H
    bins=[]
    for j in range(T//B):
        s += [-2-j]*H
        bins += [list(range(len(s),len(s)+B))]
        s += [0]*B
    return s,bins

def apply(A,B):
    s,bins=instance(A,B)
    T=sum(A)
    assert len(set(s))==len(A)+len(bins)+2
    assert len([b for a,b in zip([None]+s,s) if a!=b and b==0])==len(bins)+1
    for order in permutations(range(len(A))):
        I=0; dest=[]
        for i in order:
            a=A[i]
            if I+a>B:break
            dest.extend([i+1]*a);I=(I+a)%B
        else:
            assert len(dest)==T
            Q=defaultdict(deque)
            for j in range(T):Q[s[j]].append(j)
            p=s[:]
            for i,sym in zip(sum(bins,[]),dest):
                j=Q[sym].popleft()
                p[i],p[j]=p[j],p[i]
            assert len(set(p))==sum(a!=b for a,b in zip([None]+p,p))
            return True
    return False

assert apply([4,4,5,4,4,5],13)
assert not apply([4,4,4,4,4,6],13)
print(nchecked,"exact word distances agree with BFS; one feasible and one infeasible packing checked.")
