from itertools import combinations
from math import comb
def det(A):
    n=len(A)
    sign=prev=1
    for i in range(n-1):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return 0
        if i!=j:
            A[i],A[j]=A[j],A[i]
            sign=-sign
        v=A[i][i]
        for h in range(i+1,n):
            for l in range(i+1,n):
                z=A[h][l]*v-A[h][i]*A[i][l]
                assert z%prev==0
                A[h][l]=z//prev
        prev=v
    return sign*A[-1][-1]
for m in (3,4,5):
    N=comb(m+2,2)
    e0=2*m+(m!=3)
    for k in range(3,(N-1)//m+1):
        for j in range(1,m):
            r=comb(j+2,2)
            D={a+k*b for b in range(j+1) for a in range(j-b+1)}
            M=N-1-k*(m-j)
            assert max(D)<=M
            V=[sorted(D.union(extra)) for extra in
               combinations(sorted(set(range(M+1))-D),r-len(D))]
            cnt=0
            for p in range(e0-2*j,N-r):
                W=[0]*N
                for b in range(p+1):
                    for a in range(p-b+1):
                        z=k*b+a
                        if z<N: W[z]+=comb(p,b)*comb(p-b,a)*3**b*2**a
                for B in V:
                    A=[[W[N-1-u-v] if u+v<N else 0 for v in B] for u in B]
                    assert det(A)!=0
                    cnt+=1
            print(m,k,j,len(V),cnt)
