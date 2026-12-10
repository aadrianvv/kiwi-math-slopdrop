from random import Random
from itertools import combinations
from functools import lru_cache
from verify_speyer_two_ray_terminal_grouping import cols
from verify_speyer_ballot_divided_symmetrization import bits,cyc,components
from verify_speyer_positive_envelope import exact
from verify_speyer_saturated_dense_spanning_exterior import remap
from explore_speyer_strict_three_flag_receiver_geometry import w3
from verify_speyer_singleton_two_flag_threshold import w2

def check(R,p,k,z):
    E=len(R)-1;r=R[E];i=r-k;n=E.bit_count()
    if R[E^p]!=r or len(components(E,R.__getitem__))!=1:return None
    So=E^p
    N=tuple(R[sum((b if X>>j&1 else 0) for j,b in enumerate(bits(So)))] for X in range(1<<(n-1)))
    D=len(N)-1
    assert len(z)==n-1
    rk=lambda X:R[X|p]-1
    if len(components(So,R.__getitem__))!=1 or len(components(So,rk))!=1 or any(rk(x)==0 for x in bits(So)):return None
    def top(M,H,E,augment=False,signed=False):
        rank=M[E]-M[H]
        if rank<1:return 0
        rem=E^H
        if E& H!=H or not rem:return 0
        rho=lambda X:M[X|H]-M[H]
        if any(rho(x)==0 for x in bits(rem)):return 0
        ff=cyc(rem,rho)
        nn=rem.bit_count()+augment
        ii=rank
        if ii>nn-rank:return 0
        a=exact(rank,nn,[(remap(X,rem),v) for X,v in ff if not augment or v<rank],ii)
        # Raw word sum is already signed for disconnected terminations.
        return a
    mx=[0]
    for b in bits(So):mx.extend([x|b for x in mx])
    cc=[F for F in range(1,D) if all(N[F|x]>N[F] for x in bits(D^F))]
    @lru_cache(None)
    def mt(F,G):
        return top(R,F,G,augment=True)
    @lru_cache(None)
    def nt(F,G):
        return top(N,F,G,augment=True)
    @lru_cache(None)
    def ms(F):
        return top(R,F,E,signed=True)
    @lru_cache(None)
    def ns(F):
        return top(N,F,D,signed=True)
    @lru_cache(None)
    def gg(T):
        return w3(N,z,*T) if len(T)==3 else w2(N,z,*T)
    total=old=0;plus=minus=0
    def flags(pref):
        nonlocal total,old,plus,minus
        if len(pref)==k:
            xs=[mx[g] for g in pref]
            added=False
            ff=[]
            for x in xs:
                if R[x|p]==R[x]:added=True
                ff.append(x|p if added else x)
            a=ms(ff[-1]);b=ns(pref[-1])
            for j in range(k):
                if a:a*=mt(ff[j-1] if j else 0,ff[j])
                if b:b*=nt(pref[j-1] if j else 0,pref[j])
                if not a and not b:return
            w=gg(tuple(pref))
            if w:
                total+=w*a;old+=w*b
                plus+=max(0,w*(a-b));minus+=max(0,w*(b-a))
            return
        for g in cc:
            if not pref or pref[-1]!=g and pref[-1]&g==pref[-1]:flags(pref+[g])
    flags([])
    ans=exact(r,n,cyc(E,R.__getitem__),i)
    con=exact(r-1,n-1,[(remap(F,So),a) for F,a in cyc(So,rk)],i)
    fN=cyc(D,N.__getitem__)
    exactold=exact(r,n-1,fN,i)
    assert old==exactold,(old,exactold,p,k,z)
    assert ans==total+con,(ans,total,con,p,k,z)
    return ans,total,con,old,plus,minus

if __name__=='__main__':
    Q=Random(692563)
    counters={}
    for k in (2,3):
        ct=0
        for r,n in [(4,8),(5,9),(5,10)]:
            for j in range(12):
                V=Q.sample(range(1,1<<r),n);R=cols(V);p=1<<Q.randrange(n)
                if R[-1]!=r:continue
                ans=check(R,p,k,Q.sample([13**j for j in range(n-1)],n-1))
                if ans is None:continue
                ct+=1
                if ans[-1]>0:print('negative individual difference',k,V,p,ans,flush=True)
            print(k,r,n,'checked',ct,flush=True)
