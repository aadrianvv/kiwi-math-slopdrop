from functools import lru_cache
from verify_speyer_ballot_divided_symmetrization import cyc,rank,one
from verify_speyer_free_separator_transfer import vamos
from itertools import combinations

def envelope(u,f,nf,h,L):
    nR=(L+1)*h+2*u
    nB=nR-f
    H=(1<<h)-1
    T=((1<<f)-1)<<h
    B=((1<<nB)-1)<<(h+f)
    C=((1<<nR)-1)<<(h+nR)
    E=H|T|B|C
    assert E.bit_count()==(2*L+3)*h+4*u and E.bit_count()==E.bit_length()
    coreR=lambda X:min((X.bit_count(),u)+tuple(k+(X&~F).bit_count() for F,k in nf))
    rtable=tuple(coreR(X) for X in range(1<<f))
    def R(X):
        a=(X&H).bit_count();b=(X&B).bit_count();q=(X&C).bit_count();t=rtable[(X&T)>>h]
        return min(min(h+u,a+t+b)+q,h+u+min(u,t+b))
    left=[(F<<h,k) for F,k in nf]+[(T,u),(H|T|B,h+u)]
    right=[(H|C,h+u)]+[(H|C|(F<<h),h+u+k) for F,k in nf if k<u]
    flats=tuple(sorted(left+right,key=lambda fk:(fk[0].bit_count(),fk[0])))
    return R,flats,E

def exact(r,n,fs,i):
    @lru_cache(None)
    def weight(mask):
        z=[]
        for j,(F,_) in enumerate(fs):
            if mask>>j&1:z.append((F,-1-sum(w for G,w in z if G&F==G)))
        return 1+sum(w for _,w in z)
    L=n-r-i;K=r-i;D=i-1
    scans={}
    for j,(X,z) in enumerate(fs):scans.setdefault(X.bit_count()-1,[]).append((j,2*z))
    @lru_cache(None)
    def count(a,b,d,m):
        if (a,b,d)==(L,K,D):return weight(m)
        x=a+b+2*d;y=2+2*(b+d)
        out=0
        for da,db,dd in ((1,0,0),(0,1,0),(0,0,1)):
            aa=a+da;bb=b+db;ddd=d+dd
            if aa>L or bb>K or ddd>D:continue
            dx=da+db+2*dd;dy=2*(db+dd)
            nm=m
            for j in range(1,dx+1):
                for bit,z in scans.get(x+j,()):
                    if y+dy*j//dx>z:nm|=1<<bit
            out+=count(aa,bb,ddd,nm)
        return out
    return count(0,0,0,0)

if __name__=='__main__':
    fano=(3,7,tuple((sum(1<<(v-1) for v in J),2) for J in combinations(range(1,8),3) if rank(J)==2))
    for label,core in [('Fano',fano),('Vámos',vamos)]:
        u,f,nf=core
        h0 = max(1,f-2*u+1)
        for h,L in [(h0,0),(h0+1,0),(4,1),(8,2)]:
            R,fs,E=envelope(u,f,nf,h,L)
            assert all(R(F)==k and all(R(F^p)==k for p in (1<<j for j in range(F.bit_length()) if F>>j&1)) and all(R(F|p)>k for p in (1<<j for j in range(E.bit_length()) if (E^F)>>j&1)) for F,k in fs)
            if h==h0:assert sorted(cyc(E,R))==sorted(fs)
            r=R(E);n=E.bit_count()
            g=tuple(exact(r,n,fs,i) for i in range(1,r+1))
            if h==h0:assert g==tuple(one(r,n,fs,i) for i in range(1,r+1))
            assert min(g)>=0,(label,h,L,g)
            print(label,h,L,r,n,g,flush=True)
