import itertools, random, sys
from math import factorial as F
from flint import fmpq_poly,fmpq
X=fmpq_poly([0,1]); X2=X*X-1
Pl=[fmpq_poly([1]),X]
for j in range(1,40): Pl.append(((2*j+1)*X*Pl[j]-j*Pl[j-1])/(j+1))
def mul(A,B): return A[0]*B[0]+X2*A[1]*B[1], A[0]*B[1]+A[1]*B[0]
def fg(ms):
    Z=(fmpq_poly([1]),fmpq_poly([0])); e=(X,fmpq_poly([1]))
    for m in ms: Z=mul(Z,(Pl[m-1],Pl[m-1].derivative()/m))
    Z=mul(Z,mul(e,e)); return X2*Z[1]/2, Z[0]/2
def der(p,j):
    for _ in range(j): p=p.derivative()
    return p
def Pt(ms,ks,tau=None):
    f,g=fg(ms);c=sum(ms);d=c+sum(ks);s=len(ks);tot=fmpq_poly([0])
    for j in range(s+1):
        for O in itertools.combinations(range(s),j):
            U=[i for i in range(s) if i not in O];u=len(U)
            ThO=fmpq_poly([1])
            for i in O: ThO*=X*Pl[ks[i]]-Pl[ks[i]-1]
            PU=fmpq_poly([1])
            for i in U: PU*=Pl[ks[i]]
            cO=c+sum(ks[i] for i in O)
            w=fmpq(F(d+u-1),F(d)) if tau is None else fmpq(F(d+u),F(d))*tau**u
            tot+=w*der(ThO*(cO*f*PU+X2*g*PU.derivative()),j)
    return tot
def strict(P,Q):
    g=P.gcd(Q); P=P/g;Q=Q/g
    n=P.degree()
    if Q.degree()!=n+1: return False
    P=P/P[n]; Q=Q/Q[n+1]
    while n>=1:
        a=Q[n]-P[n-1]
        Rm=(X+a)*P-Q
        if Rm.degree()!=n-1 or Rm[n-1]<=0: return False
        Q,P,n=P,Rm/Rm[n-1],n-1
    return True
if __name__=="__main__":
    random.seed(1)
    taus=[fmpq(0),fmpq(1,10),fmpq(1,4),fmpq(1,2),fmpq(3,4),fmpq(9,10),fmpq(1)]
    from collections import Counter
    C=Counter()
    for trial in range(300):
        ms=[random.choice([1,1,2,3,5]) for _ in range(3)]; ks=[random.choice([1,1,2,3,6]) for _ in range(random.randint(1,4))]
        for w in ("ext","int"):
            m2=list(ms);k2=list(ks)
            if w=="ext": m2[0]+=1
            else: k2[0]+=1
            Q=Pt(m2,k2)
            C[w,"true",strict(Pt(ms,ks),Q)]+=1
            for t in taus:
                ok=strict(Pt(ms,ks,t),Q); C[w,str(t),ok]+=1
                if not ok and C[w,str(t),ok]<2: print("fail",w,t,ms,ks)
    for k,v in sorted(C.items()): print(k,v)
