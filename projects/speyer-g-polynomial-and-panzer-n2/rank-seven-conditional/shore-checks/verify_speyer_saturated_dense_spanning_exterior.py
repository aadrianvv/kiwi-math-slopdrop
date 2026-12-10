from itertools import combinations
from verify_speyer_two_ray_terminal_grouping import cols
from verify_speyer_ballot_divided_symmetrization import cyc,components
from verify_speyer_positive_envelope import exact

def rank_oracle(E,r,fs):
    return lambda X:min([X.bit_count(),r]+[u+(X&~F).bit_count() for F,u in fs])

def remap(X,E):
    return sum(1<<j for j,t in enumerate(i for i in range(E.bit_length()) if E>>i&1) if X>>t&1)

def check_general(E,r,fs,T,q,check_rank=False):
    n=E.bit_count(); c=n-r;i=c-2
    rf=rank_oracle(E,r,fs)
    assert rf(E^T)==r and rf(T)==q and T.bit_count()==2*q+1 and (T,q) in fs
    # The test instances have ground E contiguous, and direct flat enumeration can
    # be expensive. In the small witness independently validate all connectivity,
    # rank, and cyclic-flat data.
    if check_rank:
        assert set(cyc(E,rf))==set(fs)
        assert all(rf(X)+rf(E^X)>=r+2 for X in range(1,E) if X.bit_count()>=2 and (E^X).bit_count()>=2)
        assert all(rf(1<<j)==1 and rf(E^(1<<j))==r for j in range(n))
        assert all(2*rf(X)>=X.bit_count() for X in range(1,T) if X&T==X and rf(X)<q)

    ff_T=[(remap(F,T),u) for F,u in fs if F!=T and F&T==F]
    A=exact(q,2*q+2,ff_T,q)
    def ext_term(L,u):
        # Cofree extension of M/L has its proper cyclic-flat labels already
        # shifted by one both in rank and in size.
        ext=E^L; free=1<<ext.bit_count()
        f0=[(remap(F-L,ext)|free,v-u+1) for F,v in fs if F!=L and F&L==L]
        cc=ext.bit_count()-r+u
        return exact(r-u+1,ext.bit_count()+1,f0,cc) if cc>=1 else 0
    K=ext_term(T,q)
    for D,d in fs:
        if D&T or rf(D|T)!=d+q or (D|T,d+q) not in fs:continue
        DD=[(remap(F,D),u) for F,u in fs if F!=D and F&D==F]
        top_signed=exact(d,D.bit_count(),DD,D.bit_count()-d)
        K-=top_signed*ext_term(D|T,d+q)

    lhs=exact(r,n,fs,i)
    assert lhs==A*K,(r,c,i,lhs,A,K)
    print('r,c,q,g,A,K',r,c,q,lhs,A,K,flush=True)
    if check_rank:
        for j in range(n):
            x=1<<j
            if not T&x:continue
            NX=E^x; NR=lambda X:rf(X)
            fN=cyc(NX,NR)
            fN1=[(remap(F,NX),u) for F,u in fN]
            gN=exact(r,n-1,fN1,i)
            T0=T^x
            aN=exact(q,2*q+1,[(remap(F,T0),u) for F,u in fN if F!=T0 and F&T0==F],q)
            assert gN==aN*K,(j,gN,aN,K)
            if aN:print('positive comparator',j,gN,aN,flush=True)
    return lhs,A,K

if __name__=='__main__':
    r=7;E=(1<<14)-1;T=127;U=15;G=49;H=U+sum(1<<j for j in range(7,13))
    assert check_general(E,r,[(U,2),(G,2),(T,3),(H,6)],T,3,check_rank=True)[0]>0
    # T with an exterior triangle D; the saturated crossing prefix U+D
    # really contributes and must factor with the disjoint D prefix.
    D=896;q=3;r=8;E=(1<<16)-1
    old=[(15,2),(49,2),(127,3)]
    fs=old+[(D,2)]+[(X|D,u+2) for X,u in old]
    assert check_general(E,r,fs,127,q,check_rank=True)[0]>0
    # T is a free product of the direct sum of p balanced rank-two atoms
    # and a rank-one uniform on 3 points. The exterior is a uniform free
    # product factor with just enough points to span the whole matroid.
    for p in (1,2,3,4):
        q=2*p+1;d=q+1;r=q+d;n=2*r;E=(1<<n)-1;T=(1<<(2*q+1))-1
        verts=[15<<(4*k) for k in range(p)]
        F=[(sum(verts[j] for j in range(p) if X>>j&1),2*X.bit_count()) for X in range(1,1<<p)]
        lhs,A,K=check_general(E,r,F+[(T,q)],T,q)
        if p>=3:assert A==lhs==0
        else:assert A>0 and lhs>0
