# exact truncated power series check of de Bruijn's identity and the shift equation (*)
from fractions import Fraction as Fr
from math import factorial, comb
from sympy import bernoulli
N=14; M=2*N+2   # keep coefficients < M
def mul(a,b,n):
    c=[Fr(0)]*n
    for i,ai in enumerate(a[:n]):
        if ai:
            for j,bj in enumerate(b[:n-i]): c[i+j]+=ai*bj
    return c
def comp(a,b,n):  # a(b(y)), b[0]=0
    r=[Fr(0)]*n; p=[Fr(1)]+[Fr(0)]*(n-1)
    for k in range(n):
        if k: p=mul(p,b,n)
        if a[k]:
            for i in range(n): r[i]+=a[k]*p[i]
    return r
def powser_sqrt(a,n):  # a[0]=1
    r=[Fr(1)]+[Fr(0)]*(n-1)
    for k in range(1,n):
        s=a[k]-sum(r[i]*r[k-i] for i in range(1,k))
        r[k]=s/2
    return r
def log1p_ser(a,n): # log(1+a), a[0]=0
    lg=[Fr(0)]+[Fr((-1)**(k+1),k) for k in range(1,n)]
    return comp(lg,a,n)
def exp_ser(a,n):
    e=[Fr(1,factorial(k)) for k in range(n)]
    return comp(e,a,n)
# 2(z-log(1+z))/z^2 = sum_{k>=0} 2(-1)^k z^k/(k+2)
q=[Fr(2*(-1)**k,k+2) for k in range(M)]
r=powser_sqrt(q,M); u=[Fr(0)]+r[:M-1]
# invert u
v=[Fr(0),Fr(1)]+[Fr(0)]*(M-2)
for it in range(M):
    uv=comp(u,v,M)
    v=[v[i]-(uv[i]-(1 if i==1 else 0)) for i in range(M)]
assert comp(u,v,M)==[Fr(0),Fr(1)]+[Fr(0)]*(M-2)
vj=[v[j]*factorial(j) for j in range(M)]
lhs=[vj[2*k+1]/(2**k*factorial(k)) for k in range(N)]
Bs=[Fr(0)]*N
for j in range(2,N+1):
    bj=bernoulli(j); Bs[j-1]=Fr(int(bj.p),int(bj.q))/(j*(j-1))
rhs=exp_ser(Bs,N)
print("identity sum 2^-k v_{2k+1} x^k/k! = exp B(x) through x^%d:"%(N-1), lhs==rhs)
print("coefficients:",[str(c) for c in lhs[:7]])
# shift (*): logJ(x)-logJ(x/(1+x)) = (1/x+1/2)log(1+x)-1
L=log1p_ser([Fr(0)]+lhs[1:],N)
sh=[Fr(0)]+[Fr((-1)**(k-1)) for k in range(1,N)]  # x/(1+x)
Ls=comp(L,sh,N)
lhs2=[L[i]-Ls[i] for i in range(N)]
# (1/x+1/2)log(1+x)-1: log(1+x)=sum (-1)^{k+1}x^k/k
lg=[Fr(0)]+[Fr((-1)**(k+1),k) for k in range(1,N+1)]
rhs2=[(lg[i+1]+lg[i]/2)-(1 if i==0 else 0) for i in range(N)]
print("shift equation (*) through x^%d:"%(N-1), lhs2==rhs2)
