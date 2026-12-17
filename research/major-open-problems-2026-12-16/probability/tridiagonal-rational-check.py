from fractions import Fraction as F
from math import comb

def add(*a):
    out={}
    for d in a:
        for idx,c in d.items(): out[idx]=out.get(idx,0)+c
    return {i:c for i,c in out.items() if c}
def sc(k,a): return {i:k*c for i,c in a.items()}
def mul(a,b):
    out={}
    for (i,j),u in a.items():
        for (k,l),v in b.items():
            idx=(i+k,j+l)
            out[idx]=out.get(idx,0)+u*v
    return {i:c for i,c in out.items() if c}
def power(a,n):
    out={(0,0):1}
    for _ in range(n): out=mul(out,a)
    return out
def divide_one_minus_w(a):
    N=max(i for i,j in a); T=max(j for i,j in a); out={}
    for j in range(T+1):
        tot=0
        for i in range(N+1):
            tot+=a.get((i,j),0)
            if i<N and tot: out[i,j]=tot
        assert tot==0
    return out
def bernstein_lower(a,L,R,lo,hi):
    N=max(i for i,j in a); T=max(j for i,j in a)
    q=[[F(0)]*(T+1) for _ in range(N+1)]
    for (i,j),c in a.items():
        for k in range(i+1):
            q[k][j]+=c*comb(i,k)*L**(i-k)*(R-L)**k
    out=[]
    for i in range(N+1):
        v=[sum(q[k][j]*F(comb(i,k),comb(N,k)) for k in range(i+1))
           for j in range(T+1)]
        out.append(sum(c*(lo if c>=0 else hi)**j for j,c in enumerate(v)))
    return min(out)
one={(0,0):1}; w={(1,0):1}; tau={(0,1):1}
P={(i,j):c for i,j,c in [(5,0,-12),(8,1,22),(9,0,-34),(11,0,26),
 (12,1,17),(14,1,-50),(15,0,68),(17,0,-32),(18,1,-17),(20,1,32),
 (21,0,-34),(23,0,20),(26,1,-4)]}
L=F(14142135623730950,10**16); U=L+F(1,10**16); R=F(112247,100000)
assert L**2<2<U**2 and R**6>2
assert bernstein_lower(P,F(1),R,L,U)>F(1,10)
t=add(sc(2,power(w,6)),sc(-1,one))
omt=add(one,sc(-1,t)); u=mul(mul(tau,w),omt)
H=add(power(w,15),sc(3,mul(power(t,4),u)),sc(-1,power(add(t,u),5)))
L=F(7937005259840997,10**16); U=L+F(1,10**16); s0=F(945,1000)
assert L**3<F(1,2)<U**3 and s0**6<F(5,7)
assert bernstein_lower(divide_one_minus_w(H),s0,F(1),L,U)>F(1,10)

# Exact path recurrence check of the returned word counts (fair counting weights).
from collections import defaultdict
N=18; Z=[0,1]+[0]*(N-1); I=[1]+[0]*N
def m(a,b): return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(N+1)]
def plus(a,b): return [x+y for x,y in zip(a,b)]
def geom(a):
    out=I[:]
    for i in range(1,N+1): out[i]=sum(a[j]*out[i-j] for j in range(1,i+1))
    return out
S=[0]*(N+1); A=S[:]
for _ in range(N+1):
    S=plus(Z,m(Z,m(m(A,A),S))); A=plus(Z,m(Z,m(S,A)))
B=m(A,A)
G=geom(m(Z,plus(S,B)))
GF=m(G,plus(m(S,geom(m(S,A))),m(B,geom(m(S,B)))))
states={(1,0):1}; counts=[]
for n in range(1,N+1):
    d=defaultdict(int)
    for (a,b),c in states.items():
        for v in (0,1):
            u,w1=-v*a-b,a
            if u<0 or (u==0 and w1<0): u,w1=-u,-w1
            d[u,w1]+=c
    states=d; counts.append(states.get((0,1),0))
assert GF[1:]==counts
print(counts)
