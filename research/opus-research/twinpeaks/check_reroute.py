# Checks the rerouting map of Proposition C on the 4x4 torus (random two-peak time fields):
# the image has the single peak p, its times below s list the path in order, and x is recovered
# from the image plus the set of ranks used by the p-part of the path.
import random
n=4;N=16;random.seed(1)
nb=[[((i+1)%n)*n+j,((i-1)%n)*n+j,i*n+(j+1)%n,i*n+(j-1)%n] for i in range(n) for j in range(n)]
def peaks(x): return [v for v in range(N) if all(x[u]>x[v] for u in nb[v])]
def up(x,v):
    P=[v]
    while True:
        u=min(nb[v],key=lambda t:x[t])
        if x[u]>=x[v]: return P
        v=u;P.append(v)
cnt=bad=0
while cnt<20000:
    x=[random.expovariate(1) for _ in range(N)]
    pk=peaks(x)
    if len(pk)!=2: continue
    p,q=pk if random.random()<.5 else pk[::-1]
    A={v:up(x,v) for v in range(N)}
    E=[(z,w) for z in range(N) for w in nb[z] if A[z][-1]==p and A[w][-1]==q]
    z,w=random.choice(E); path=A[z][::-1]+A[w]
    s=random.choice([.01,.1,1.])
    y=[t+s for t in x]; us=sorted(x[b] for b in path)
    for b,u in zip(path,us): y[b]=s*u/(s+u)
    ok=len(set(path))==len(path) and peaks(y)==[p] and sorted((b for b in range(N) if y[b]<s),key=lambda b:y[b])==path
    inv=[y[b]*s/(s-y[b]) for b in path]; ranks={us.index(x[b]) for b in A[z]}
    rec=[inv[i] for i in range(len(path)) if i in ranks]+[inv[i] for i in range(len(path)) if i not in ranks][::-1]
    ok=ok and all(abs(r-x[b])<1e-6*(1+x[b]) for r,b in zip(rec,path)) and sum(y)<=sum(x)+s*N+1e-9
    bad+=not ok; cnt+=1
print("configurations",cnt,"failures",bad)
