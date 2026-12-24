from itertools import product
N=11; I=[1]+[0]*N
def mul(a,b):return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(N+1)]
def plus(a,b):return [x+y for x,y in zip(a,b)]
def geom(a):
    s=I[:]
    for i in range(1,N+1):s[i]=sum(a[j]*s[i-j] for j in range(1,i+1))
    return s
def cont(w,l):
    a,b=1,0
    for v in w: a,b=(l-v)*a-b,a
    return a
for wa,wb in [(1,1),(2,3)]:
 X=[0,wa]+[0]*(N-1); Y=[0,wb]+[0]*(N-1)
 S=[0]*(N+1); A=S[:]
 for _ in range(N+1):
    S=mul(X,geom(mul(Y,mul(A,A))))
    A=mul(Y,geom(mul(X,mul(S,S))))
 G=geom(plus(mul(X,mul(S,S)),mul(Y,mul(A,A))))
 GF=mul(G,plus(mul(mul(S,S),geom(mul(mul(S,S),A))),mul(mul(A,A),geom(mul(mul(A,A),S)))))
 counts=[]
 for n in range(1,N+1):
    c=0
    for w in product((-1,1),repeat=n):
       p0=cont(w,0)==0
       c+=int(p0)*wa**w.count(-1)*wb**w.count(1)
       for l in (-1,1):
          assert (cont(w,l)==0)==(n%2==1 and all(w[i]==l for i in range(0,n,2)))
       if n%3!=2: assert not p0 and cont(w,-2) and cont(w,2)
    counts.append(c)
 assert counts==GF[1:],(counts,GF)
 print((wa,wb),counts)
for d in (3,4,7):
 for n in range(1,N+1):
  for w in product((0,d),repeat=n):
   for near in (0,d):
    for offset in (-1,0,1):
     m=2 if offset==0 else 3
     predicted=n%m==m-1 and all(w[i-1]==near for i in range(1,n+1) if i%m)
     assert (cont(w,near+offset)==0)==predicted,(d,n,w,near,offset)
print('gap>=3 all exact word checks pass')
