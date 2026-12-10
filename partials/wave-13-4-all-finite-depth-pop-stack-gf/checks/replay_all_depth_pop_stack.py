"""Exact matrix first-return replay against canonical block coefficient DP."""
from collections import Counter
from math import comb

def automaton(k):
    states=['I']+[f'D{j}' for j in range(k)]+[f'T{j}' for j in range(1,k)]+['H0','H1','R']
    acc=['I','H0','H1','R']
    U,D=Counter(),Counter()
    for a in acc:
        D[a,'D0']+=1
        if k>=2:D[a,'D1']+=1
    for j in range(k):
        a=f'D{j}'
        D[a,a]+=1
        if j+1<k:D[a,f'D{j+1}']+=1
        U[a,f'T{j}' if j else 'H0']+=1
    for j in range(1,k):
        a=f'T{j}'
        U[a,a]+=1
        U[a,f'T{j-1}' if j>1 else 'H1']+=1
    for a in ['I','H0','H1','R']:U[a,a]+=1
    U['H1','R']+=1
    return states,acc,U,D

def mul(A,B):
    right={}
    for (j,k),b in B.items():right.setdefault(j,[]).append((k,b))
    out=Counter()
    for (i,j),a in A.items():
        for k,b in right.get(j,[]):out[i,k]+=a*b
    return out

def matrices(N,k):
    states,acc,U,D=automaton(k)
    identity=Counter({(s,s):1 for s in states})
    E,P,L,R=[identity],[identity],[mul(U,D)],[U]
    for n in range(1,N+1):
        a=Counter()
        for i in range(n):a.update(mul(L[i],E[n-1-i]))
        E.append(a)
        R.append(mul(a,U))
        L.append(mul(mul(U,a),D))
        b=a.copy()
        for i in range(n):b.update(mul(R[i],P[n-1-i]))
        P.append(b)
    return [sum(c.get(('I',j),0) for j in acc) for c in P]

def blocks(N,k):
    dp=[Counter() for _ in range(N+1)]
    for p in range(1,N+1):dp[p][p]=1
    B={}
    for ell in range(1,N+1):
        for d in range(1,N+1):
            # Zero-drop layer of length ell, or a positive-drop layer of
            # length 1..ell followed by a uniquely folded repeat run.
            B[ell,d]=1+sum(comb(d,r)*comb(ell,r+1)
                         for r in range(1,min(d,ell-1,k-1)+1))
    for n in range(1,N+1):
        for h,a in dp[n].items():
            for d in range(1,h+1):
                for ell in range(1,N-n+1):
                    dp[n+ell][h+ell-d]+=a*B[ell,d]
    return [1]+[sum(d.values()) for d in dp[1:]]

if __name__=='__main__':
    N=30
    for k in range(1,11):
        a=matrices(N,k)
        assert a==blocks(N,k),k
        if k==1:assert a==[comb(2*n,n)//(n+1) for n in range(N+1)]
        print(f'depth {k}: n<= {N} agrees; first terms {a[:10]}')
    print('310 exact GF coefficients agree with independent block DP.')
