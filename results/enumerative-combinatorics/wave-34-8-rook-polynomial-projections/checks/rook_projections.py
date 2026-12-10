from itertools import product,combinations,permutations

def convex(A):
 m,n=len(A),len(A[0])
 span=lambda x:bool(x) and x[-1]-x[0]+1==len(x)
 R=[tuple(j for j in range(n) if A[i][j]=='1') for i in range(m)]
 C=[tuple(i for i in range(m) if A[i][j]=='1') for j in range(n)]
 return all(map(span,R+C)) and all(set(x)&set(y) for x,y in zip(R,R[1:]))
def key(A):
 return tuple(x.count('1') for x in A),tuple(x.count('1') for x in zip(*A))
def rook(A):
 m,n=len(A),len(A[0]);d={0:1}
 for R in A:
  e=d.copy()
  for s,a in d.items():
   for i,x in enumerate(R):
    if x=='1' and not(s>>i&1):
     e[s|1<<i]=e.get(s|1<<i,0)+a
  d=e
 return tuple(sum(a for s,a in d.items() if s.bit_count()==k) for k in range(min(n,m)+1))
def slow(A):
 return tuple(sum(all(A[i][j]=='1' for i,j in zip(I,J))
                  for I in combinations(range(len(A)),k)
                  for J in permutations(range(len(A[0])),k))
              for k in range(min(len(A),len(A[0]))+1))
def check(A,B,delta):
 assert convex(A) and convex(B) and key(A)==key(B)
 assert rook(A)[3]-rook(B)[3]==delta
A=('00111','11110','11000');B=('11100','11110','00011')
assert slow(A)==(1,9,22,14) and slow(B)==(1,9,22,15)
for s in range(7):
 repeat=lambda W:tuple(w[:2]+w[2]*s+w[2:] for w in W)
 check(repeat(A),repeat(B),-1-s)
A=('0110','0111','1110','1000');B=('1100','1110','0111','0010')
assert slow(A)==(1,9,22,16,2) and slow(B)==(1,9,22,15,2)
for r,s in product(range(7),repeat=2):
 pad=lambda W:('01'+'0'*(2+s),)*r+tuple(w[:2]+w[1]*s+w[2:] for w in W)
 check(pad(A),pad(B),1+s)
for n in (3,4):
 rows=['0'*i+'1'*(j-i)+'0'*(n-j) for i in range(n) for j in range(i+1,n+1)]
 seen={};cnt=0
 for A in product(rows,repeat=3):
  if not convex(A):continue
  cnt+=1;p=rook(A);k=key(A)
  assert seen.setdefault(k,p)==p
 print('3 x',n,cnt,'convex boards;',len(seen),'ordered projection pairs')
print('Both independently computed witnesses and 56 family members passed.')
