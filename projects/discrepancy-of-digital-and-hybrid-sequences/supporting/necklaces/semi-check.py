"""Small independent checks of the semi-perfect construction."""
from collections import Counter

def check(b,m):
    rows=[[j for j in range(m) if not i&j] for i in range(m)]
    w=bytearray()
    for n in range(b**m):
        z=[]
        for _ in range(m):
            n,c=divmod(n,b)
            z.append(c+1)
        w.extend(sum(z[j] for j in a)%b for a in rows)
    last=(b-1)*m*b**(m-1)
    w[last:]=w[-1:]+w[last:-1]
    w=bytes(w)
    assert w[:len(w)//2]!=w[len(w)//2:]
    assert w[last-m:last]==w[-m:]
    for h in range(1,m+1):
        size=m*b**h
        for start in range(0,len(w),size):
            block=w[start:start+size]
            block+=block[:h-1]
            if h<m:
                for i in range(m):
                    assert len({block[j:j+h] for j in range(i,size,m)})==b**h
            else:
                counts=Counter(block[i:i+h] for i in range(size))
                assert len(counts)==b**m and set(counts.values())=={m}
    if m>=16:
        q=m//2
        left=len(w)-m*b**(q+2)+1
        right=len(w)-m*b**(q+1)+1
        assert len(w)-left < b**m
        for a,bound in [(left,right),(right,len(w))]:
            assert len({w[i:i+m] for i in range(a,bound-m+1)}) < bound-m+1-a
    print('Passed',b,m,flush=True)

for args in [(2,4),(2,8),(3,4),(3,8),(4,8),(2,16)]:
    check(*args)
