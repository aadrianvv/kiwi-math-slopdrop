"""Finite consistency checks for the period-set draft. Run with Python 3."""
def periods(n):
    return {tuple(i for i in range(1,n+1) if not ((x^(x>>i))&((1<<(n-i))-1))) for x in range(1<<(n-1))}
def code(n,P):
    m,q=n,n
    out=[]
    while True:
        assert q in P
        d=next((d for d in P if d<m and d%q),None)
        if d is None:break
        out.append(d)
        h=d%q
        P=tuple(p-d for p in P if p>d)
        m-=d
        if m>q: assert q%d==0
        q=min(h,q-h,m)
    return tuple(out)
def upper(n,j,u,B):
    # Number of partitions of N=n+1 with specified rescaled upper sum u.
    m=n+1-(u<<j)
    if m<0:return 0
    z=[1]+[0]*m
    for i in range(j):
        for v in range(1<<i,m+1):
            z[v]+=z[v-(1<<i)]
    return z[m]*B[u]
def test():
    M=18
    B=[1]
    for i in range(1,M+2): B.append(sum(B[:i//2+1]))
    K,E=[1],[1]
    for n in range(1,M+1):
        ps=periods(n)
        assert len(ps)==len({code(n,p) for p in ps})
        K.append(len(ps))
        E.append(sum(2*p[0]<=n for p in ps))
        assert K[n]==E[n]+sum(K[:(n+1)//2])
        assert K[n]==sum(upper(n,j,u,B)//B[u]*E[u-1] for j in range((n+1).bit_length()) for u in range(1,n+2))
        for p in ps:
            if 2*p[0]>n:continue
            u=p[0]
            s=max(n-i for i in p if n-i<u)
            assert all(i%u==0 for i in p if i<=n-u)
            assert n%u<=s and n-n%u in p
            if 100*s>49*n:assert n-s+n-u-s in p
    print('Checks passed through length',M,K)
if __name__=='__main__':test()
