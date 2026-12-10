from itertools import product,combinations
from verify_speyer_free_separator_transfer import vamos,joined,sort,mask,profiles_g
from verify_speyer_nested_cap_bound import u

def matroid_axioms(r,n,fs):
    E=(1<<n)-1; fs=((0,0),)+fs+((E,r),)
    for (F,k),(G,l) in combinations(fs,2):
        if F&G==F:
            assert 0<l-k<(G^F).bit_count()
        else:
            assert F&G!=G
            downs=[(Z,p) for Z,p in fs if Z&F&G==Z]
            ups=[(Z,p) for Z,p in fs if (F|G)&Z==(F|G)]
            meet,m=max(downs,key=lambda zp:zp[0].bit_count())
            join,j=min(ups,key=lambda zp:zp[0].bit_count())
            assert all(Z&meet==Z for Z,p in downs)
            assert all(Z&join==join for Z,p in ups)
            assert k+l>=j+m+((F&G)^meet).bit_count()

def check_profile(m,b,use_uniform=True):
    s=b+1
    ff=[vamos]*(m-1)+([(s,2*s,())] if use_uniform else [vamos])
    r,n,old=joined(ff)
    head=mask((0,2,4)); off=8*(m-1); hlen=4*(m-2)
    news=[]
    # Repetition code with distance b+1, sufficient for the fixture.
    for serial,x in enumerate(product((0,1),repeat=hlen//(b+1))):
        switches=[z for z in x for i in range(b+1)]+[0]*(hlen-len(x)*(b+1))
        loc=head|sum(1<<(8+2*j+z) for j,z in enumerate(switches))
        if use_uniform:
            loc|=(((1<<(2*s))-1)^(1<<(serial%2)))<<off
        else:
            loc|=mask((0,1,2,4,6))<<off
        assert loc.bit_count()==r+b-1
        news.append((loc,r-1))
    fs=sort(old+tuple(news))
    matroid_axioms(r,n,fs)
    union=0; inter=(1<<n)-1
    for F,k in fs: union|=F; inter&=F
    if len(news)>1 or not use_uniform:
        assert union==(1<<n)-1 and inter==0
    assert all(any(F&G not in (F,G) for G,l in fs) for F,k in fs)
    if n<=16:
        before=dict(profiles_g(r,n,old)); after=dict(profiles_g(r,n,fs))
        for i in range(1,r+1):
            assert before.get(i,0)-after.get(i,0)==len(news)*(u(b,r+b,i)+u(b,r+b-1,i-1))
    return r,n,len(news)

if __name__=="__main__":
    print(check_profile(2,1,False))
    for m,b in [(3,1),(3,2),(4,1),(4,2),(4,3),(5,3),(5,4)]:
        print(check_profile(m,b))
