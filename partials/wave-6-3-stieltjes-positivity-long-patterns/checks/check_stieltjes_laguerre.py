from math import comb,factorial
for s in (0,1):
 for N in range(1,11):
  A=[[(-1)**k*comb(j+s,j-k) if k<=j else 0 for k in range(N)] for j in range(N)]
  G=[[factorial(i+j+s)//(factorial(i)*factorial(j)) for j in range(N)] for i in range(N)]
  for i in range(N):
   assert sum(abs(A[i][k])*2**k for k in range(N))==(3**i if s==0 else (3**(i+1)-1)//2)
   for j in range(N):
    value=sum(A[i][a]*G[a][b]*A[j][b] for a in range(N) for b in range(N))
    assert value==(factorial(i+s)//factorial(i) if i==j else 0)
print("Exact Laguerre/Hankel diagonalization and weighted row sums checked through order ten.")
