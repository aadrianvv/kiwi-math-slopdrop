from fractions import Fraction
import random,itertools
from collections import Counter
from search_speyer_single_free_diagonal import rank
from verify_speyer_half_imbalance_receiver import bits,subs
def w2(R,z,F,H):
    n=len(z);E=(1<<n)-1;r=R[E]
    ab=[(int(bool(F&(1<<i))), int(bool(H&(1<<i)))) for i in range(n)]
    lines=set()
    for i,j in itertools.combinations(range(n),2):
        a,b=[ab[i][v]-ab[j][v] for v in range(2)]
        if a or b:lines.add((a,b,z[j]-z[i]))
    xs=set()
    for (a,b,c),(d,e,f) in itertools.combinations(lines,2):
        dd=a*e-b*d
        if not dd:continue
        uu=Fraction(c*e-b*f,dd);vv=Fraction(a*f-c*d,dd)
        if uu>0 and vv>0:xs.add((uu,vv))
    count=0
    for u,v in xs:
        tw=Counter()
        for i,(a,b) in enumerate(ab):tw[z[i]+u*a+v*b]|=1<<i
        M=0; nonco=0
        for t in sorted(tw,reverse=True):
            Q=tw[t];U=M|Q
            if Q.bit_count()>1:
                rr=R[U]-R[M]
                nonco+=rr-sum(R[U^e]<R[U] for e in bits(Q))
            M=U
        count+=nonco>=2
    return count

def basis(E,R,z):
    B=0
    for i in sorted(bits(E),key=lambda e:z[e.bit_length()-1],reverse=True):
        if R(B|i)>R(B):B|=i
    return B

def threshold(R,z,p,H):
    n=len(z);E=(1<<n)-1
    z0=z[p.bit_length()-1]
    HP=H^p;O=E^H
    oldR=lambda X:R[X|p]-1
    ts={Fraction(z[b.bit_length()-1]-z[a.bit_length()-1]) for a in bits(HP) for b in bits(O)
        if z[b.bit_length()-1]>z[a.bit_length()-1]}
    w=0
    for t in sorted(ts):
        f=[z[i]+(int(bool(HP&(1<<i)))*t) for i in range(n)]
        vals=sorted(set(f[p.bit_length()-1] if False else f[i] for i in range(n) if (1<<i)!=p))
        eps=min((b-a for a,b in zip(vals,vals[1:])),default=1)/3
        lo=[f[i]-eps*int(bool(HP&(1<<i))) for i in range(n)]
        hi=[f[i]+eps*int(bool(HP&(1<<i))) for i in range(n)]
        x,y=basis(E^p,oldR,lo),basis(E^p,oldR,hi)
        if (x&HP).bit_count()==(y&HP).bit_count():continue
        f[p.bit_length()-1]=z0+t
        w+=not bool(basis(E,lambda X:R[X],f)&p)
    return w

if __name__=='__main__':
    rng=random.Random(384)
    checks=low=0
    for r,n in [(3,6),(4,7),(4,8),(5,8)]:
        for _ in range(32):
            V=rng.sample(range(1,2**r),n)
            R=[rank([V[e.bit_length()-1] for e in bits(X)]) for X in range(1<<n)]
            E=(1<<n)-1
            if R[E]!=r:continue
            pp=1<<rng.randrange(n);z=rng.sample([7**a for a in range(n)],n)
            if R[E^pp]!=r:continue
            HH=[X for X in subs(E) if X&pp and X!=E and X!=pp and all(R[X|a]>R[X] for a in bits(E^X))]
            D=z.copy();D[pp.bit_length()-1]=-7**n
            oldR=lambda X:R[X|pp]-1
            B=basis(E^pp,oldR,D)
            for H in HH:
                actual=w2(R,z,pp,H); out=threshold(R,z,pp,H)
                assert actual==out,(V,z,pp,H,actual,out)
                checks+=1
                alt=w2(R,D,pp,H); expected=R[H]-1-(B&H).bit_count()
                assert alt==expected,(V,D,pp,H,alt,expected)
                low+=1
    print('arbitrary threshold and lowest mark',checks,low)
