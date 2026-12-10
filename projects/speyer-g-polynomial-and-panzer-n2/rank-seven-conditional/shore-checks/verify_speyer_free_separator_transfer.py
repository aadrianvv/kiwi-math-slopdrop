from functools import lru_cache
from itertools import product
from collections import Counter
from verify_speyer_cap_delannoy_probabilities import words, slope


@lru_cache(None)
def profiles_g(r,n,flats):
    # Independent alternating-chain count, no use of transfer.
    c=n-r
    coeff=Counter()
    for i in range(1,min(r,c)+1):
        for w in words(r-i,c-i,i-1):
            ys=slope(w)
            marked=[]
            for F,k in flats:
                if ys[F.bit_count()-1]>2*(k-1):
                    marked.append((F,-1-sum(v for G,v in marked if G&F==G)))
            coeff[i]+=1+sum(v for G,v in marked)
    return tuple(sorted((i,x) for i,x in coeff.items() if x))


def sort(fs):
    return tuple(sorted(fs,key=lambda fk:(fk[0].bit_count(),fk[0])))


def joined(factors):
    r=n=0; fs=[]
    for j,(r0,n0,fs0) in enumerate(factors):
        mask=(1<<n)-1
        if j: fs.append((mask,r))
        fs.extend((mask | (F<<n),r+k) for F,k in fs0)
        r+=r0; n+=n0
    return r,n,sort(fs)


def aux(factor, left, right):
    r,n,flats=factor; P,e=left; Q,f=right
    rr=r+P+1-Q-f; nn=n+2-e-f
    if not 0<rr<nn: return ()
    ff=[]
    for F,k in flats:
        h=F.bit_count(); kk=k+P+1; hh=h+1-e
        if kk<rr and kk<hh:
            ff.append(((F<<1)|1 if e==0 else F,kk))
    return profiles_g(rr,nn,sort(ff))


def transfer(factors):
    balance=sum(f[0] for f in factors); ext=(-1,1)
    states=[(P,e) for P in range(balance) for e in range(2)]
    coeff=Counter()
    for mid in product(states,repeat=len(factors)-1):
        s=(ext,)+mid+(ext,)
        pol={1+sum(e for P,e in mid):1}
        for j,fac in enumerate(factors):
            nxt=Counter()
            for g,b in aux(fac,s[j],s[j+1]):
                for i,a in pol.items(): nxt[i+g-1]+=a*b
            pol=nxt
            if not pol: break
        coeff.update(pol)
    return tuple(sorted((i,x) for i,x in coeff.items() if x))


def mask(es): return sum(1<<e for e in es)
u12=(1,2,())
u23=(2,3,())
u24=(2,4,())
u25=(2,5,())
par=(2,4,sort(((mask((0,1)),1),)))
sparse=(3,6,sort(((mask((0,1,2)),2),(mask((0,3,4)),2),(mask((1,3,5)),2))))
vamos=(4,8,sort((mask((2*i,2*i+1,2*j,2*j+1)),3) for i,j in [(0,1),(0,2),(0,3),(1,2),(1,3)]))

if __name__=="__main__":
    factors=[u12,u23,u24,u25,par,sparse,vamos,joined([par,u12])]
    checked=0
    cases=list(product(factors,repeat=2))+list(product([u12,u23,par,sparse],repeat=3))
    for ff in cases:
        actual=profiles_g(*joined(ff))
        target=transfer(ff)
        assert actual==target,(ff,actual,target)
        checked+=1
    print(f"Checked {checked} ordered free products against direct alternating Delannoy evaluation.")
    print("Vamos x Vamos:", dict(transfer([vamos,vamos])))
