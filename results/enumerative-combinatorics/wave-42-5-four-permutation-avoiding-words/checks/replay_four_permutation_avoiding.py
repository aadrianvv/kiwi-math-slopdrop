from collections import deque
from itertools import combinations

def check(w, n):
    for S in combinations(range(n),4):
        projected = []
        for x in w:
            if x in S and (not projected or projected[-1]!=x):
                projected.append(x)
        assert all(len(set(projected[j:j+4]))<4 for j in range(len(projected)-3))

def solve(n):
    sets=list(combinations(range(n),4))
    relevant=[tuple(j for j,s in enumerate(sets) if i in s) for i in range(n)]
    root=(0, tuple(b'' for _ in sets))
    q=deque([(*root,b'')])
    seen={root}
    while q:
        m,A,w=q.popleft()
        if m==n:
            return w,len(seen)
        # Introduce symbols in first-appearance order, which loses no unlabeled word.
        for x in range(min(n,m+1)):
            a=list(A)
            for j in relevant[x]:
                s=a[j]
                i=s.find(x)
                if s and s[-1]==x:
                    continue # Projection contracts the repeated terminal symbol.
                if i>=0:
                    a[j]=s[i+1:]+bytes([x])
                elif len(s)<3:
                    a[j]=s+bytes([x])
                else:
                    break
            else:
                state=(max(m,x+1),tuple(a))
                if state not in seen:
                    seen.add(state)
                    q.append((*state,w+bytes([x])))
    raise AssertionError("no word")

for n in range(2,8):
    w,s=solve(n)
    check(w,n)
    assert len(w)==2**(n-2)+1
    print(f"n={n}: exact minimum {len(w)}; explored {s} automaton states")
for n in range(4,13):
    W=[]
    for i in range(1,n-1):
        W=W+[i]+W
    check([0]+W+[n-1],n)
print("checked the recursive construction directly in all projections through n=12")
for k in range(4,8):
    for n in range(k-1,12):
        b=k-3
        q,r=divmod(n-2,b)
        w=[0]
        j=1
        for t in range(b):
            Z=[]
            for _ in range(q+(t<r)):
                Z=Z+[j]+Z
                j+=1
            w+=Z
        w+=[n-1]
        assert len(w)==2+(b-r)*(2**q-1)+r*(2**(q+1)-1)
        for S in combinations(range(n),k):
            P=[]
            for x in w:
                if x in S and (not P or P[-1]!=x):
                    P.append(x)
            assert all(len(set(P[i:i+k]))<k for i in range(len(P)-k+1))
print("verified the general concatenated construction for 4 <= k <= 7 and n <= 11")
