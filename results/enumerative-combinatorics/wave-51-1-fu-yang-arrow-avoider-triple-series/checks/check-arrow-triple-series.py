from collections import Counter
from itertools import combinations, permutations

def coefficients(N):
    # State: 132,312 not using max, inversions, left length,
    # increasing pairs crossing max, increasing pairs right of max.
    D=[Counter(),Counter({(0,0,0,0,0,0):1})]
    for n in range(2,N+1):
        f=Counter()
        for (a,b,i,l,x,j),v in D[n-1].items():
            f[a+x,b+j,i,n-1,0,0]+=v
        for k in range(1,n):
            e=n-k
            for (a,b,i,l,x,j),v in D[k].items():
                r=k-l-1
                for (A,B,I,L,X,J),w in D[e].items():
                    R=e-L-1
                    state=(a+A+(e-1)*x+l*(I+L),
                           b+B+(e-1)*(j+r),
                           i+I+(e-1)*r+e,
                           l+L,x+X+l*(R+1),j+J+r)
                    f[state]+=v*w
        D.append(f)
    return D

def avoids(p):
    z=len(p)
    pos={v:i for i,v in enumerate(p)}
    starts=[0]
    for i in range(1,z):
        if p[i]>p[starts[-1]]:
            starts.append(i)
    for a,b in zip(starts,starts[1:]+[z]):
        for i in range(a,b):
            u,v=p[i], p[i+1] if i+1<b else p[a]
            if any(pos[t]>i for t in range(u+1,v)):
                return False
    return True

def record(p):
    n=len(p); l=p.index(n)
    a=b=i=x=j=0
    for s,t in combinations(range(n),2):
        i+=p[s]>p[t]
        if p[s]<p[t]:
            x+=s<l<t
            j+=l<s
    for s,t,u in combinations(range(n),3):
        if l not in (s,t,u):
            a+=p[s]<p[u]<p[t]
            b+=p[t]<p[u]<p[s]
    return a,b,i,l,x,j

def direct(n):
    return Counter(record(p) for p in permutations(range(1,n+1)) if avoids(p))

if __name__=='__main__':
    ds=coefficients(10)
    for n in range(1,9):
        assert ds[n]==direct(n),n
    print('Independent exhaustive check of every joint state, n=1..8, passed')
    for n in range(1,11):
        outs=[Counter(),Counter()]
        for (a,b,i,l,x,j),v in ds[n].items():
            outs[0][a+x]+=v
            outs[1][b+j]+=v
        if n<=7:
            print(n, [[f[j] for j in range(max(f)+1)] for f in outs])
        print('size',n, 'state count',len(ds[n]),'total',sum(ds[n].values()))

if __name__=='__main__':
    # Independently solve the first-moment equations coefficientwise.
    N=len(ds)-1
    t,l,r,x,j,i,a,b,zdt=([0]*(N+1) for _ in range(9))
    def conv(u,v,n):
        return sum(u[k]*v[n-k] for k in range(1,n))
    for n in range(1,N+1):
        t[n]=(n==1)+t[n-1]+conv(t,t,n)
        zdt[n]=(n-1)*t[n-1]
        l[n]=zdt[n]+2*conv(t,l,n)
        r[n]=conv(t,t,n)+2*conv(t,r,n)
        j[n]=conv(t,r,n)+2*conv(t,j,n)
        x[n]=conv(l,r,n)+conv(l,t,n)+2*conv(t,x,n)
        i[n]=i[n-1]+2*conv(t,i,n)+sum((r[k]*(n-k-1)+t[k]*(n-k))*t[n-k] for k in range(1,n))
        a[n]=a[n-1]+x[n-1]+2*conv(t,a,n)+sum(x[k]*(n-k-1)*t[n-k]+l[k]*(i[n-k]+l[n-k]) for k in range(1,n))
        b[n]=b[n-1]+j[n-1]+2*conv(t,b,n)+sum((j[k]+r[k])*(n-k-1)*t[n-k] for k in range(1,n))
        actual=[sum(v*s[h] for s,v in ds[n].items()) for h in range(6)]
        assert actual==[a[n],b[n],i[n],l[n],x[n],j[n]]
        assert r[n]==(n-1)*t[n]-l[n]
        assert t[n]==sum(ds[n].values())
    print('Independent algebraic first-moment recursions match all six marginals through n=10')
