from mpmath import mpf,gamma as G,binomial as C,mp
def M(n,k,p):
    q=p/(p-1); return G(1+1/p)**(n-k)*G(1+1/q)**k/G(1+(n-k)/p+k/q)
for n in (2,3,4,5,8,12,20):
  r=[]
  for p in (1.02,1.1,1.3,1.6,2):
    p=mpf(p)
    F=sum(C(n,k)*M(n,k,p)*M(n,n-k,p) for k in range(n+1))
    R=sum(C(n-1,k)*M(n-1,k,p)*M(n-1,n-1-k,p)*mpf(n+1)/((n-k)*(k+1)) for k in range(n))
    r.append(mp.nstr(F/R,5))
  print(n,r)
