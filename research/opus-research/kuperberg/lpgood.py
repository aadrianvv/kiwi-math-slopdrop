# l_p balls: goodness condition 2 of PROOF.md reduces to sum_k binom(n, n/2+d(k-n/2)) <= (2/g)^n, d=|1/p-1/q|
from mpmath import mpf,gamma as G,mp
w=0
for n in range(1,41):
    for i in range(0,201):
        d=mpf(i)/200; g=G((3+d)/2)*G((3-d)/2)
        S=sum(G(n+1)/(G(1+mpf(n)/2+d*(k-mpf(n)/2))*G(1+mpf(n)/2-d*(k-mpf(n)/2))) for k in range(n+1))
        r=S*(g/2)**n
        if n>1 and i<200: w=max(w,r)
        assert r<=1+mpf(10)**-12,(n,d,r)
print("holds on the grid n<=40, d in {0,1/200,...,1}; largest ratio for n>1, d<1:",mp.nstr(w,8))
