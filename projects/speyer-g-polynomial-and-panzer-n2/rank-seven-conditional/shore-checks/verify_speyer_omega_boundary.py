import random
from itertools import combinations
from functools import lru_cache
from verify_speyer_free_separator_transfer import profiles_g,sort,vamos,joined,par,u24,sparse
from verify_speyer_cap_delannoy_probabilities import words,slope
from verify_speyer_near_free_separators import matroid_axioms
from search_speyer_single_free_diagonal import flats


@lru_cache(None)
def one(r,n,fs,i):
    if not 1<=i<=min(r,n-r): return 0
    value=0
    for word in words(r-i,n-r-i,i-1):
        ys=slope(word)
        marked=[]
        for F,k in fs:
            if ys[F.bit_count()-1]>2*(k-1):
                marked.append((F,-1-sum(v for G,v in marked if G&F==G)))
        value+=1+sum(v for G,v in marked)
    return value


@lru_cache(None)
def endpoint(r,n,fs,A,B,ra,rb,want):
    # Reindex the ground of the interval minor A<=B.
    inds=[i for i in range(n) if (B^A)>>i&1]
    sub=sort((sum(1<<j for j,i in enumerate(inds) if F>>i&1),k-ra)
             for F,k in fs if A!=F!=B and (F&A)==A and (F&B)==F)
    return one(rb-ra,len(inds),sub,want)


def checks(r,n,fs):
    E=(1<<n)-1
    all_cuts=0; chains=0
    for S,k in ((-1,-1),)+fs:
        smooth=tuple((F,h) for F,h in fs if S!=-1 and F&S in (F,S))
        exc=tuple((F,h) for F,h in fs if (F,h) not in smooth)
        if not exc: continue
        i=max(r+F.bit_count()-2*h for F,h in exc)
        if i>min(r,n-r): continue
        js=tuple((F,h) for F,h in exc if r+F.bit_count()-2*h==i)
        assert all(one(r,n,fs,j)==one(r,n,smooth,j) for j in range(i+1,min(r,n-r)+1))
        corr=0
        def walk(ch,j0):
            if ch:
                yield ch
            for j in range(j0,len(js)):
                if not ch or ch[-1][0]&js[j][0]==ch[-1][0]:
                    yield from walk(ch+(js[j],),j+1)
        for ch in walk((),0):
            ext=((0,0),)+ch+((E,r),)
            term=1
            for j,((A,a),(B,b)) in enumerate(zip(ext,ext[1:])):
                want=(B.bit_count()-b if j==0 else b-a)
                term*=endpoint(r,n,fs,A,B,a,b,want)
            corr+=term
            if len(ch)>1: chains+=1
        assert one(r,n,fs,i)==one(r,n,smooth,i)-corr,(r,n,S,i,corr)
        all_cuts+=1
    return all_cuts,chains


if __name__=="__main__":
    rng=random.Random(381)
    found=chains=cases=0
    for rr,n in [(3,6),(4,8),(5,10),(5,11),(6,12)]:
        for j in range(40):
            rr0,conn,fs=flats(rng.sample(range(1,2**rr),n))
            if rr0==rr and conn:
                a,b=checks(rr,n,fs); found+=a; chains+=b;cases+=1
    for ff in [(vamos,vamos),(sparse,sparse),(par,u24,vamos)]:
        rr,n,fs=joined(ff)
        a,b=checks(rr,n,fs); found+=a;chains+=b;cases+=1
    print("checked",found,"eligible cuts across",cases,"matroids;",chains,"terms with multi-flat forced chains")
