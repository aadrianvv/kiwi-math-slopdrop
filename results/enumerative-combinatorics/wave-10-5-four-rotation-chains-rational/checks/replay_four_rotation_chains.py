from itertools import permutations, combinations
from functools import lru_cache

@lru_cache(None)
def pat(w):
    return tuple(sorted(w).index(x)+1 for x in w)
def rot(w,s):
    return w[s:]+w[:s]
def parse(p, kind):
    """Test the necessary template properties, independently of quartet tests."""
    m=len(p)
    assert p[-1]==m
    if m<=3: return
    k=p.index(m-1)
    left,right=p[:k],p[k+1:-1]
    if kind==1324:
        if not right:
            parse(p[:-1],kind)
        else:
            assert not left or min(left)>max(right)
            assert tuple(sorted(left))==left
            parse(pat(right+(m,)),kind)
        return
    if not left:
        parse(pat(p[1:]),kind)
        return
    a,b=min(left),max(left)
    lower=tuple(x for x in right if x<a)
    upper=tuple(x for x in right if x>b)
    inside=tuple(x for x in right if a<x<b)
    if kind==1234:
        assert tuple(sorted(left,reverse=True))==left
        if inside:
            assert tuple(sorted(right,reverse=True))==right
        else:
            assert tuple(sorted(lower,reverse=True))==lower
            assert tuple(sorted(upper,reverse=True))==upper
    else:
        assert not inside and tuple(sorted(left))==left
        assert right==upper+lower and tuple(sorted(lower))==lower
        assert all(upper[j] in (min(upper[j:]), max(upper[j:])) for j in range(len(upper)))
def verify_templates(m):
    for kind in (1234,1342,1324):
        q=tuple(map(int,str(kind)))
        bad={rot(q,s) for s in range(4)}
        count=0
        for p in permutations(range(1,m)):
            p=p+(m,)
            if not any(pat(w) in bad for w in combinations(p,4)):
                parse(p,kind)
                count+=1
        print("template",kind,m,count,flush=True)
def verify_counts(n):
    reps=tuple(tuple(map(int,x)) for x in ("1234","1432","1243","2431","1324","1423"))
    cnt=[0]*6
    banned={(r,q):{rot(q,s) for s in range(4-r)} for q in reps for r in range(4)}
    inds=list(combinations(range(n),4))
    masks=[sum(j<3 for j in ids) for ids in inds]
    for p in permutations(range(1,n+1)):
        color=[pat(tuple(p[i] for i in ids)) for ids in inds]
        brute=[]
        blocks=[{pat(w) for w in combinations(rot(p,s),4)} for s in range(4)]
        for t,q in enumerate(reps):
            a=not any(w in banned[r,q] for w,r in zip(color,masks))
            b=not any(rot(q,s) in blocks[s] for s in range(4))
            assert a==b
            cnt[t]+=a
    print("counts",n,*cnt,flush=True)
if __name__=="__main__":
    for m in range(4,9): verify_templates(m)
    for n in range(4,9): verify_counts(n)
