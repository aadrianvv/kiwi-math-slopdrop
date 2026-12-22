# q_k(n,d) = 2 sum_{m=d+2,d+4..<=n} sum_{a+b=m,a,b>=1} C(k,a)C(l,b) beta(a,b) E[Phi(T)^{k-a} Phi(-T)^{l-b}], T~N(0,1/m)
import sys,pickle
from math import comb
from flint import arb,ctx
ctx.prec=260
N=int(sys.argv[1])
pi=arb.pi(); s2=arb(2).sqrt()
def Phi(t): return (arb(-t)/s2).erfc()/2
# beta(a,b): angle = sqrt(2 pi m) M(a,b), M=(1/2pi) int w^a conj(w)^b dx, w=exp(-x^2/2)(1+i erfi(x/sqrt2))/2
from flint import acb
h=arb(1)/40
nodes=[]
j=0
while True:
    s=h*(j+arb(1)/2)
    if float(s)>46: break
    x=s.sinh(); 
    e=(-x*x/2).exp(); im=e*(x/s2).erfi()
    nodes.append((acb(e/2,im/2),s.cosh()*h/pi)); j+=1   # doubled by symmetry
beta={}
pw=[]
cur=[acb(c) for _,c in nodes]  # weight * |w|^{...}
W=[w for w,_ in nodes]
R=[(w*w.conjugate()).real for w in W]
# M(a,b): even/odd: |w|^{2b} w^{a-b}
import functools
Wp=[[acb(1)]*len(W)]
for a in range(N): Wp.append([p*w for p,w in zip(Wp[-1],W)])
Rp=[[c for _,c in nodes]]
for b in range(N//2): Rp.append([p*r for p,r in zip(Rp[-1],R)])
for m in range(3,N+1):
    f=(2*pi*m).sqrt()
    for b in range(1,m//2+1):
        a=m-b
        S=arb(0)
        for r,w in zip(Rp[b],Wp[a-b]): S+=r*w.real
        beta[a,b]=beta[b,a]=S*f
print('beta check m=4', beta[1,3]*8+beta[2,2]*6, 'beta(1,2)*6',beta[1,2]*6)
E={}
ht=arb(1)/16
for m in range(3,N+1):
    # T = u/sqrt m
    L=N-m
    us=[ht*j for j in range(0,16*20+1)]
    P=[Phi(u/arb(m).sqrt()) for u in us]; Q=[1-p for p in P]
    wt=[(-u*u/2).exp()/(2*pi).sqrt()*ht for u in us]
    # top level by symmetric
    Pp=[wt]; 
    for i in range(L): Pp.append([x*p for x,p in zip(Pp[-1],P)])
    Qp=[[arb(1)]*len(us)]
    for i in range(L): Qp.append([x*p for x,p in zip(Qp[-1],Q)])
    half=[]
    for i in range(L+1):
        S=arb(0); 
        for x,y in zip(Pp[i],Qp[L-i]): S+=x*y
        half.append((S,Pp[i][0]*Qp[L-i][0]))
    top=[half[i][0]+half[L-i][0]-half[i][1] for i in range(L+1)]
    for lev in range(L,-1,-1):
        for i in range(lev+1): E[m,i,lev-i]=top[i]
        top=[top[i]+top[i+1] for i in range(lev)]
q={}
for n in range(3,N+1):
    v={}
    for m in range(3,n+1):
        for k in range(1,n//2+1):
            l=n-k; S=arb(0)
            for a in range(max(1,m-l),min(k,m-1)+1):
                b=m-a
                S+=comb(k,a)*comb(l,b)*beta[a,b]*E[m,k-a,l-b]
            v[m,k]=S
    for d in range(1,n-1):
        for k in range(1,n//2+1):
            S=arb(0)
            for m in range(d+2,n+1,2): S+=v[m,k]
            q[n,d,k]=q[n,d,n-k]=2*S
pickle.dump({K:v.mid().str(45,radius=False) for K,v in q.items()},open(f'q{N}.pkl','wb'))
print(max(float(v.rad()/v.mid()) for v in q.values()))
print('d=1 n=4',q[4,1,1],q[4,1,2],' n=6 d=1 k=2 (1-2/15)',q[6,1,2])
