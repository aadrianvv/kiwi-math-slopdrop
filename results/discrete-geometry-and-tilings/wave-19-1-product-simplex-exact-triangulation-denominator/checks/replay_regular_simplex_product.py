from itertools import product
from math import comb

def denominator(m,n,o,q):
    # (1-s^(no))^(m/o) (1-s^(nq))^(m/q) / (1-s^n)
    d={}
    for i,j in product(range(m//o+1),range(m//q+1)):
        k=n*(i*o+j*q)
        d[k]=d.get(k,0)+(-1)**(i+j)*comb(m//o,i)*comb(m//q,j)
    running=0; a={}
    for i in range(0,2*m*n+1,n):
        running+=d.get(i,0)
        if running:a[i]=running
    assert running==0
    return a

def eval_numerator(m,n,o,q,j):
    def f(i,e):
        return comb(i//e + m//e-1,m//e-1) if i>=0 and i%e==0 else 0
    return sum(a*f(j-k,o)*f(j-k,q) for k,a in denominator(m,n,o,q).items())

for r,n in [(1,2),(2,2),(2,4),(3,2)]:
    m=1<<r
    grid=range(m)
    g=list(product(grid,repeat=2))
    min_coeff=0; last=0
    for j in range((2*m-1)*n+2):
        vals={(o,q):eval_numerator(m,n,o,q,j) for o,q in product((1,2),repeat=2)}
        for a,b in g:
            t=sum((-1)**((a&u).bit_count()+(b&v).bit_count())*
                  vals[1+bool(u),1+bool(v)] for u,v in g)
            assert t%(m*m)==0 and t>=0
            if t:last=j
        if j>=(2*m-1)*n:
            assert not any(vals.values())
    for mask in range(1,1<<m):
        A={i for i in grid if mask>>i&1}
        H={a for a in grid if {a^i for i in A}==A}
        assert (m-len(A))%len(H)==0
        pick={min(A)^h for h in H}
        weights={i:1+(m-len(A))//len(H)*(i in pick) for i in A}
        assert sum(weights.values())==m and all(weights[i]==weights[i^h] for i,h in product(A,H))
    print(f'r={r}, m={m}, N={n}: all character coefficients nonnegative, last numerator degree {last} in s; all face weights checked')
