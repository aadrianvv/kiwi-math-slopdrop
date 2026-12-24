from itertools import product,combinations,permutations
from fractions import Fraction as F
def proj(v,u,q):
    # v in units h/q and u in units h
    return max(0,(v-q)//q-1 if v%q==0 else v//q-1) if v>q*(u+2) else min(u,v//q)
def grid(v,u,q):
    z=max(0,min(u,v//q),-(-(v-2*q)//q))
    assert z==proj(v,u,q)
    return z
def scalar():
    z=0
    for x in product(range(11),repeat=5):
        u=v=a=b=0
        for y in x:
            w=grid(y,u,2)
            a+=abs(w-u)*2;b+=abs(y-v)
            u,v=w,y
            assert a<=b
        z+=1
    return z
print('scalar paths',scalar())
m=4; d=4; q=2*d; H=16; J=4
I=list(range(m)); edges=list(combinations(I,2))
def zero():return [[0]*m for _ in I]
def sub(A,B):return [[a-b for a,b in zip(U,V)] for U,V in zip(A,B)]
def mul(A,B):return [[sum(A[i][j]*B[j][k] for j in I) for k in I] for i in I]
def norm(A):return sum(abs(u) for row in A for u in row)
def trace(pairs,order,mask):
    D=[[[H*int(i==j and j in mask) for j in I] for i in I]]+[zero() for l in range(J)]
    V=[zero() for l in range(J+1)]
    tv=[0]*(J+1)
    P0=zero()
    visits=0
    path=[]
    for t in range(m+1):
        B=set(order[t:]);P=[[q*int(i==j) for j in I]for i in I]
        for i,j in pairs:
            if i in B and j in B:
                P[i][j]=P[j][i]=1
                P[i][i]-=1;P[j][j]-=1
        delta=sub(P,P0)
        old=D[:]; exact=D[0]
        for l in range(1,J+1):
            DD=sub(D[l-1],old[l-1])
            T1=mul(delta,old[l-1]);T2=mul(P,DD)
            W=mul(P,D[l-1]);exact=mul(P,exact)
            rows=[[grid(W[i][j],old[l][i][j],q) for j in I] for i in I]
            for i in I:
                assert sum(rows[i])<=H and sum(x[i] for x in rows)<=H
                for j in I:
                    assert W[i][j]==V[l][i][j]+T1[i][j]+T2[i][j]
                    assert 0<=exact[i][j]-rows[i][j]*q**l<=2*l*q**l
                    if delta[i][j]:visits+=sum(x!=0 for x in old[l-1][j])
                    if DD[i][j]:visits+=sum(P[z][i]!=0 for z in I)
            tv[l]+=norm(sub(rows,old[l]))
            assert tv[l]<=2*m*H*l
            V[l]=W; D[l]=rows
        path.append(D[:]);P0=P
    return visits,path
def graph():
    cnt=short=0
    for i in range(1<<len(edges)):
        E=[e for j,e in enumerate(edges) if i>>j&1]
        for order in permutations(I):
            v,full=trace(E,order,I);cnt+=1
            if order!=(0,1,2,3):continue
            tot=0
            for j in range(16):
                mask=[a for a in I if j>>a&1]
                vv,R=trace(E,order,mask);tot+=vv
                for x,y in zip(R,full):
                    for U,W in zip(x,y):
                        assert all(U[a][b]==W[a][b]*(b in mask) for a in I for b in I)
                short+=1
            assert tot==8*v
    return cnt,short
print('full deletion orders and restrictions',graph())
def reject():
    # rho=1/2, r=2, one grid unit 1/8
    opts=[(max(4,u)**2,(max(4,v)+1)**2) for u in range(9)for v in range(10) if abs(u-v)<=1]
    c=0
    for ws in product(opts,repeat=3):
        sa=sum(x for x,y in ws); sb=sum(y for x,y in ws)
        assert all(x<=y and 4*y<=9*x for x,y in ws)
        w=[F(y,sb)*F(x,y) for x,y in ws]
        assert [x/sum(w) for x in w]==[F(x,sa) for x,y in ws]
        c+=1
    return c
print('three-weight rejection laws',reject())
C0=96*10**22
assert F(641,2**20)+F(8*C0,2**100)<F(1,512)
assert F(1,8)-F(1,2**20)>F(1,9)
assert F(1,576)-F(1,2048)>F(1,1024)
assert F(1,4)-F(3,4*2**20)>0
assert (F(8,17)-F(1,100))**2/2>F(1,10)
assert F(1,20)**3 > F(1,10**6)**2 * 10**8
assert (4*F(1,10**7))**2/10**4>=F(1,10**18)
print('constant checks ok')
