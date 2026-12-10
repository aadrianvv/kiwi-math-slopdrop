for b in range(2,151):
    a=2*b; k=3*b+3; q=4*b+2; s=3*b+1
    n=(4*b+3)*s
    caps=[s]*(b+1)+[s+1]*s
    assert len(caps)==q and sum(caps)==n and (n+1+4*b+1)//(4*b+2)<=k
    assert n//(q-1)==s+1 and n//q==s
    demands=[z-(i<k)-(b if i<2 else 0) for i,z in enumerate(caps)]
    L=[0,a]+[max(0,r-a) for r in demands[2:]]
    U=[0,a]+[min(a,r) for r in demands[2:]]
    extra=a*(k-1)-sum(L)
    assert 0<=extra<=sum(U)-sum(L)
    for i in range(q):
        move=min(extra,U[i]-L[i])
        extra-=move; L[i]+=move
    R=[r-l for r,l in zip(demands,L)]
    assert L[0]==R[1]==0 and max(L+R)<=a and min(L+R)>=0
    sizes=[(i<k)+(b if i<2 else 0) for i in range(q)]
    for counts in (L,R):
        row=[set() for i in range(a)]
        j=0
        for c,h in enumerate(counts):
            for _ in range(h):
                assert c not in row[j%a]
                row[j%a].add(c); sizes[c]+=1; j+=1
        assert {len(t) for t in row}=={k-1}
    assert sizes==caps
print("149 explicit equitable colorings; symbolic lower-bound thresholds matched")
