from math import comb

def mons(n,t,d):
    if n==1:
        if 0<=t<d: yield t
        return
    for a in range(min(t,d-1)+1):
        for m in mons(n-1,t-a,d):
            yield a+(m<<5)

def h(d,t):
    return sum((-1)**i*comb(8,i)*comb(t-i*d+5,5) for i in range(9) if t>=i*d)

def weights(d,seed=524803):
    terms=list(mons(6,d,d))
    def advance():
        nonlocal seed
        seed=(seed ^ (seed<<13)) & 0xFFFFFFFF
        seed=seed ^ (seed>>17)
        seed=(seed ^ (seed<<5)) & 0xFFFFFFFF
        return seed&1
    return [[m for m in terms if advance()] for _ in range(2)]

def rank(d,t,ff):
    row={m:i for i,m in enumerate(mons(6,t,d))}
    B=[1<<i for i in range(len(row))]
    piv=[0]*len(row)
    src=list(mons(6,t-d,d))
    r=0
    for F in ff:
        for u in src:
            x=0
            for v in F:
                j=row.get(u+v)
                if j is not None: x^=B[j]
            while x:
                k=x.bit_length()-1
                if piv[k]: x^=piv[k]
                else:
                    piv[k]=x
                    r+=1
                    break
            if r==len(row): return r,len(row),2*len(src)
    return r,len(row),2*len(src)

def wrank(d,t,q,wdeg=(0,1),seed=524803):
    def grade(m):
        return sum(j*((m>>(5*j))&31) for j in range(6))%q
    def advance():
        nonlocal seed
        seed=(seed ^ (seed<<13)) & 0xFFFFFFFF
        seed=seed ^ (seed>>17)
        seed=(seed ^ (seed<<5)) & 0xFFFFFFFF
        return seed&1
    ff=[[m for m in mons(6,d,d) if grade(m)==g and advance()] for g in wdeg]
    out=[[] for _ in range(q)]
    src=[[] for _ in range(q)]
    for m in mons(6,t,d): out[grade(m)].append(m)
    for m in mons(6,t-d,d): src[grade(m)].append(m)
    total=0
    for g in range(q):
        row={m:i for i,m in enumerate(out[g])}
        B=[1<<i for i in range(len(row))]
        piv=[0]*len(row)
        r=0
        for k,F in enumerate(ff):
            for u in src[(g-wdeg[k])%q]:
                x=0
                for v in F:
                    j=row.get(u+v)
                    if j is not None: x^=B[j]
                while x:
                    k0=x.bit_length()-1
                    if piv[k0]: x^=piv[k0]
                    else:
                        piv[k0]=x
                        r+=1
                        break
                if r==len(row):break
            if r==len(row):break
        total+=r
    return total,sum(map(len,out)),2*sum(map(len,src)),list(map(len,ff))


expected = [
 (4,9,154,426,580),(4,10,-105,546,546),
 (5,12,440,1311,1751),(5,13,-160,1686,1686),
 (6,15,1056,3276,4332),(6,16,-147,4221,4221),
 (7,19,56,9100,9156),(7,20,-2478,8652,8652),
 (8,22,642,17250,17892),(8,23,-3576,17136,17136),
 (9,25,1890,30402,32292),(9,26,-4725,31212,31212),
 (10,28,4180,50567,54747),(10,29,-5720,53262,53262),
 (11,31,8008,80234,88242),(11,32,-6259,86262,86262)
]
for d,u,hu,rr,mm in expected:
    t=0
    while h(d,t)>0:t+=1
    assert u in (t-1,t) and h(d,u)==hu
    if d<=8: r,m,_=rank(d,u,weights(d))
    else: r,m,_,_=wrank(d,u,7)
    assert (r,m)==(rr,mm) and m-r==max(hu,0)
    print(d,u,hu,r,m,flush=True)
