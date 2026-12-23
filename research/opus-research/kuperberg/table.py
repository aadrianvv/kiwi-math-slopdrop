# |K^diamond| for the ball, cube and l_p balls (closed forms)
from mpmath import mp, mpf, gamma as G, binomial as C, factorial as F, pi
mp.dps=30
def lp(n,p):
    p=mpf(p); q=p/(p-1); g=G(1+1/p)*G(1+1/q)
    return mpf(4)**n/C(2*n,n)*sum(C(n,k)*g**n/(G(1+(n-k)/p+k/q)*G(1+k/p+(n-k)/q)) for k in range(n+1))
print("n  ball(Kuperberg)  ball(formula p=2)  cube 4^n/n!  ratio")
for n in range(1,21):
    b=2**n*F(n)**2*pi**n/(F(2*n)*G(1+mpf(n)/2)**2); c=mpf(4)**n/F(n)
    print(n,mp.nstr(b,10),mp.nstr(lp(n,2),10),mp.nstr(c,10),mp.nstr(b/c,6))
print("ratio to the cube of l_p balls (p and p' give the same value)")
ps=['1.0001','1.01','1.05','1.1','1.2','1.35','1.5','1.75','2','3','10']
print("n",*ps)
for n in (2,3,4,5,8,12,20): print(n,*[mp.nstr(lp(n,p)/(mpf(4)**n/F(n)),6) for p in ps])
