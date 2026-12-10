from functools import cache
from itertools import combinations_with_replacement
from collections import Counter

@cache
def p(n,m):
    if not n or not m:return (1,)
    A,B=p(n,m-1),p(n-1,m)
    out=[0]*(n*m+1);out[:len(A)]=A
    for j,w in enumerate(B,m):out[j]+=w
    return tuple(out)

cases=0
for m in range(1,11):
    for a in range(1,19):
        for b in range(a):
            A,B=p(a,m),p(b,m)
            for t in range(m*(a+b)+3):
                c=sum((2*j-t)*A[j]*B[t-j] for j in range(max(0,t-len(B)+1),min(len(A),t+1)))
                assert c>=0 and bool(c)==(b<t<=m*(a+b)),(a,b,m,t,c)
                cases+=1
print(cases,'exact coefficient signs and zero boundaries')
atoms=0
for m in range(1,6):
    for a in range(1,6):
        for b in range(a):
            pairs=Counter()
            for X in combinations_with_replacement(range(a+1),m):
                for Y in combinations_with_replacement(range(b+1),m):
                    U=tuple(max(x,y) for x,y in zip(X[::-1],Y[::-1]))
                    V=tuple(min(x,y) for x,y in zip(X[::-1],Y[::-1]))
                    pairs[U,V]+=sum(X)-sum(Y)
            for (U,V),delta in pairs.items():
                blocks=[]
                for i,(u,v) in enumerate(zip(U,V)):
                    if u==v:continue
                    if i and u>V[i-1]:
                        blocks[-1].append(i)
                    else:blocks.append([i])
                f=sum(all(U[i]<=b for i in C) for C in blocks)
                pred=(1<<f)*sum(sum(U[i]-V[i] for i in C) for C in blocks if any(U[i]>b for i in C))
                assert delta==pred
                atoms+=1
print(atoms,'actual min/max classes matched the component formula')
