"""Exact four-processor check for LIGHT-TRAFFIC.md. Python 3.10+, SymPy.

N=6, f=q=1, m=2, r=1, lambda=1/20. Enumerate every busy mask
and superset at every population n<=N. All post-start masks chosen at
N are full, and at n>N use common full bias with difference
(n-g)/(T-lambda)+lambda/(T-lambda)^2. The polynomial-growth branch
then solves the full post-wait equation. Any nonfull post-wait mask costs
more by its missing rate times that positive difference divided by T+lambda.
No claim of asymptotic validity follows from these five instances alone.
"""

from fractions import Fraction as F
N=6
def post(n,S,c):
    while n>S.bit_count() and S<15:
        j=(~S)&(S+1)
        q=n-S.bit_count()
        # b1 occupancy bit outranks b2. Start a if binary code >= c.
        code=((S>>1)&2)+((S>>3)&1)
        if (j==2 and q==1 and code<c) or (j==4 and q<2) or (j==8 and q<3): break
        S+=j
    return S
def system(c,a,l):
    import sympy as sy
    rates=[F(1),a,F(3,7),F(27,77)]
    T=sum(rates)
    q=T+l
    st=[(n,S) for n in range(N+1) for S in range(16) if S.bit_count()<=n]
    reps=[(n,S) for n,S in st if post(n,S,c)==S]
    d=len(reps)
    masks={s:i for i,s in enumerate(reps)}
    def ix(n,S):
        return masks[n,post(n,S,c)]
    def row(n,S):
        z=[0]*(d+1)
        z[-1]=1
        val=n
        z[ix(n,S)]+=q
        if n<N:
            z[ix(n+1,S)]-=l
        else:
            z[ix(N,15)]-=l
            val+=l*((N+1)/(T-l)+l/(T-l)**2)
            z[-1]+=l/(T-l)
        for i,v in enumerate(rates):
            b=1<<i
            z[ix(n-1,S-b) if S&b else ix(n,S)]-=v
        return z,val
    rows=[row(n,S) for n,S in reps]+[([1]+[0]*d,0)]
    A=[z for z,rhs in rows]
    b=[rhs for z,rhs in rows]
    V=[F(v) for v in sy.Matrix(A).inv(method='DM').multiply(sy.Matrix(b))]
    def postcost(n,S):
        z,v=row(n,S)
        return (v-sum(w*t for w,t in zip(z,V)))/q+V[ix(n,S)]
    gap=[]
    for code in range(4):
        n=2+code.bit_count()
        S=1+((code&2)<<1)+((code&1)<<3)
        gap.append(postcost(n,S|2)-postcost(n,S))
    assert V[-1]<N+1
    positive=[]
    for n,S in st:
        choices=[k for k in range(16) if S&k==S and k.bit_count()<=n]
        assert postcost(n,post(n,S,c))==V[ix(n,S)]
        for k in choices:
            if k!=post(n,S,c):
                assert postcost(n,k)>V[ix(n,S)]
                positive.append(postcost(n,k)-V[ix(n,S)])
    return gap,V[-1],min(positive),len(st),len(positive)

if __name__=="__main__":
    for cut,num in enumerate([487800000,487767778,487760000,487750440,487740000]):
        a=F(num,10**9)
        gap,g,margin,n,k=system(cut,a,F(1,20))
        assert all((z>0 if i<cut else z<0) for i,z in enumerate(gap))
        assert margin>F(1,10**10)
        print("a =",a,"cut =",cut,"states =",n,"strict comparisons =",k,
              "gap signs =","".join("+" if z>0 else "-" for z in gap))
