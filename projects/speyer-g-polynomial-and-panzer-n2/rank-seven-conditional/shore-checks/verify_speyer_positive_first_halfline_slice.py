from random import Random
from verify_speyer_singleton_two_flag_threshold import w2,basis,bits,rank

def _greedy_sweep(R,z,X):
    E=len(R)-1;Y=E^X
    R0=lambda B:R[B]
    B=basis(E,R0,z)
    ts=sorted({z[o.bit_length()-1]-z[h.bit_length()-1] for o in bits(Y) for h in bits(X) if z[o.bit_length()-1]>z[h.bit_length()-1]})
    for t in ts:
        w=[(z[i]+t*bool(X>>i&1),int(bool(X>>i&1))) for i in range(len(z))]
        C=basis(E,R0,w)
        if C==B:continue
        incoming=C&~B;outgoing=B&~C
        assert incoming.bit_count()==outgoing.bit_count()==1
        assert incoming&X and outgoing&Y
        yield incoming,outgoing
        B=C

def two_sweeps(R,z,F,H):
    A=list(_greedy_sweep(R,z,F))
    B=list(_greedy_sweep(R,z,H))
    df=len(A);dh=len(B)
    # Right-hand tails in the H-sweep after each F element entered.
    cutoff=sum(dh-j for j,(add,drop) in enumerate(B,1) if add&F)
    # Downward tails in the F-sweep after an outside-H element left.
    exterior=sum(df+1-k for k,(add,drop) in enumerate(A,1) if not drop&H)
    return df*dh-cutoff-exterior

def half_weight(R,z,F,H):
    E=len(R)-1;G=E^F;S=H^F;O=E^H
    K=lambda X:R[X|F]-R[F]
    a=R[F]
    R0=lambda X:R[X]
    B0=basis(E,R0,z)
    k0=(B0&F).bit_count()
    if k0==a:return 0
    BB={}
    for B in range(1,len(R)):
        if B.bit_count()!=R[E] or R[B]!=R[E]:continue
        k=(B&F).bit_count()
        if not k0<k<=a:continue
        v=sum(z[p.bit_length()-1] for p in bits(B))
        if k not in BB or BB[k][0]<v:BB[k]=(v,B)
    terminal={}
    events=sorted({z[o.bit_length()-1]-z[h.bit_length()-1] for o in bits(O) for h in bits(H) if z[o.bit_length()-1]>z[h.bit_length()-1]})
    last=k0
    for t in events:
        s=[(z[i]+int(bool(H>>i&1))*t,int(bool(H>>i&1))) for i in range(len(z))]
        B=basis(E,R0,s)
        k=(B&F).bit_count()
        if k==last:continue
        assert k==last+1,(F,H,k,last,z)
        terminal[k]=(B&S).bit_count();last=k
    return sum(terminal.get(k,min(R[S],K(S)+a-k))-(BB[k][1]&S).bit_count() for k in range(k0+1,a+1))

if __name__=='__main__':
    rng=Random(768225)
    nn=0
    for n in range(5,11):
        for _ in range(30):
            r=rng.randrange(2,min(6,n-1)+1)
            V=rng.sample(range(1,1<<r),n) if (1<<r)>n else rng.choices(range(1,1<<r),k=n)
            R=[rank([v for j,v in enumerate(V) if X>>j&1]) for X in range(1<<n)]
            E=(1<<n)-1
            L=[X for X in range(1,E) if all(R[X|q]>R[X] for q in bits(E^X))]
            fs=[(F,H) for F in L for H in L if F!=H and F&H==F]
            z=rng.sample([11**a for a in range(n)],n)
            for F,H in rng.sample(fs,min(45,len(fs))):
                x=w2(R,z,F,H);y=half_weight(R,z,F,H)
                assert x==y==two_sweeps(R,z,F,H),(F,H,x,y,z,V)
                nn+=1
        print(n,nn,flush=True)
