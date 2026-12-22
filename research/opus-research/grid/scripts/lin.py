# Is there H:F2^m x F2^m -> F2 with H(b,t)+H(b^d,t)+H(b,t^d)+H(b^d,t^d)=1 for all b,t,d!=0 ? (linear system over F2)
import sys
m=int(sys.argv[1]); N=1<<m
nv=N*N
rows=[]
for d in range(1,N):
  for b in range(N):
    if b>(b^d): continue
    for t in range(N):
      if t>(t^d): continue
      mask=(1<<(b*N+t))|(1<<((b^d)*N+t))|(1<<(b*N+(t^d)))|(1<<((b^d)*N+(t^d)))
      rows.append(mask|(1<<nv))
# gaussian elimination with python ints
piv={}
ok=True
for r in rows:
  x=r
  while x & ((1<<nv)-1):
    h=(x & ((1<<nv)-1)).bit_length()-1
    if h in piv: x^=piv[h]
    else: piv[h]=x; break
  else:
    if x: ok=False; break
print(m,"consistent" if ok else "INCONSISTENT", len(piv))
