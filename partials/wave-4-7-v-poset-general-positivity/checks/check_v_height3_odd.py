from itertools import combinations_with_replacement
from check_kreweras_small import kreweras, pro

def tau(data,i):
    a,b,c=data
    freeze_b=[x==i and y==i+1 for x,y in zip(a,b)]
    freeze_c=[x==i and y==i+1 for x,y in zip(a,c)]
    freeze_a=[x or y for x,y in zip(freeze_b,freeze_c)]
    out=[]
    for row, frozen in zip(data,(freeze_a,freeze_b,freeze_c)):
        idx=[j for j,x in enumerate(row) if x in (i,i+1) and not frozen[j]]
        lower=sum(row[j]==i+1 for j in idx)
        target=list(row)
        for t,j in enumerate(idx):
            target[j]=i if t<lower else i+1
        assert target==sorted(target)
        out.append(tuple(target))
    assert all(x<min(y,z) for x,y,z in zip(*out))
    return tuple(out)

def promotion(data,q):
    for i in range(1,q):
        data=tau(data,i)
    return data

def fixed(d,j,m):
    q=d*j
    if q==3*m:  # every block is a singleton, ordinary promotion directly
        count=0
        for w in kreweras(m):
            v=w
            for _ in range(2*j): v=pro(v)
            count+=w==v
        return count
    seq=list(combinations_with_replacement(range(1,q+1),m))
    target=set(range(1,q+1))
    count=0
    for a in seq:
        legal=[b for b in seq if all(x<y for x,y in zip(a,b))]
        for b in legal:
            for c in legal:
                if set(a+b+c)!=target: continue
                x=(a,b,c)
                y=x
                for _ in range(2*j): y=promotion(y,q)
                count+=x==y
    return count

assert fixed(3,1,1)==2
assert [fixed(3,j,2) for j in (1,2)]==[2,4]
r=[fixed(3,j,3) for j in (1,2,3)]
v=fixed(9,1,3)
print("Height three order-three binomial coefficients:",r)
print("Height three order-nine coefficient:",v)
assert r==[3,14,12] and v==0
