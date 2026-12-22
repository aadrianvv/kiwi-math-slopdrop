"""Checks (a) the clock formula H(S)=E[exp(-sum_v (T_v-w_v))] against exact order counts on the 3x3 torus,
(b) the geodesic-shrinking step: geodesic preserved and A_{w'}(x) <= A_w(x,y)+N d'(x,y), on random weights (5x5 torus).
Floating point, seeded; (a) is a Monte Carlo comparison, (b) must report 0 failures."""
import random, heapq, math
def torus(n):
    return [[((i+a)%n)*n+(j+b)%n for a,b in((1,0),(-1,0),(0,1),(0,-1))] for i in range(n) for j in range(n)]
def fpp(nb,w,S):
    T=[math.inf]*len(w); par=[None]*len(w); h=[]
    for s in S: T[s]=w[s]; heapq.heappush(h,(T[s],s))
    while h:
        t,u=heapq.heappop(h)
        if t>T[u]: continue
        for v in nb[u]:
            if t+w[v]<T[v]: T[v]=t+w[v]; par[v]=u; heapq.heappush(h,(T[v],v))
    return T,par
def count(nb,S):
    N=len(nb); F=[0]*(1<<N); F[0]=1
    for s in range(1<<N):
        if F[s]:
            for v in range(N):
                if not s>>v&1 and (v in S or any(s>>u&1 for u in nb[v])): F[s|1<<v]+=F[s]
    return F[-1]
random.seed(1); nb=torus(3); N=9
for S in ([0],[0,4],[0,1]):
    M=200000; a=b=0
    for _ in range(M):
        w=[random.expovariate(1) for _ in range(N)]; T,_p=fpp(nb,w,S); z=math.exp(sum(w)-sum(T)); a+=z; b+=z*z
    m=a/M; print("H",S,"exact %.5f"%(count(nb,S)/math.factorial(N)),"MC %.5f +- %.5f"%(m,math.sqrt((b/M-m*m)/M)))
nb=torus(5); N=25; fail=0
for t in range(20000):
    e=random.choice((1,3)); w=[random.random()**e*random.choice((1,.05)) for _ in range(N)]; x,y=random.sample(range(N),2)
    T,p=fpp(nb,w,[x]); g=[y]
    while g[-1]!=x: g.append(p[g[-1]])
    lam=2.0**-random.randint(0,8); w2=w[:]
    for v in g: w2[v]*=lam
    T2,p2=fpp(nb,w2,[x]); g2=[y]
    while g2[-1]!=x: g2.append(p2[g2[-1]])
    A2,_=fpp(nb,w,[x,y])
    if g!=g2 or abs(T2[y]-lam*T[y])>1e-12 or sum(T2)>sum(A2)+N*T2[y]+1e-9: fail+=1
print("shrinking failures",fail)
