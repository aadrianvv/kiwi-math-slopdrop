# Property Q: H: G x G -> [r], G=F_2^m, s.t. for all b,tau, d!=0:
# not (H(b,tau)=H(b^d,tau) and H(b,tau^d)=H(b^d,tau^d))
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc
m=int(sys.argv[1]); r=int(sys.argv[2])
N=1<<m
def v(b,t,c): return (b*N+t)*r+c+1
top=N*N*r
S=Cadical153()
for b in range(N):
  for t in range(N):
    S.add_clause([v(b,t,c) for c in range(r)])
    for c in range(r):
      for c2 in range(c+1,r): S.add_clause([-v(b,t,c),-v(b,t,c2)])
# auxiliary e[b,b2,t] = H(b,t)==H(b2,t) for b<b2 (only need implication: same colour -> e)
eid={}
def e(b,b2,t):
  global top
  if b>b2: b,b2=b2,b
  k=(b,b2,t)
  if k not in eid:
    top+=1; eid[k]=top
    for c in range(r): S.add_clause([-v(b,t,c),-v(b2,t,c),top])
  return eid[k]
cnt=0
for d in range(1,N):
  for b in range(N):
    if b>(b^d): continue
    for t in range(N):
      if t>(t^d): continue
      S.add_clause([-e(b,b^d,t),-e(b,b^d,t^d)]); cnt+=1
# symmetry: H(0,0)=0
S.add_clause([v(0,0,0)])
res=S.solve()
print(m,r,res,cnt)
if res:
  mod=set(x for x in S.get_model() if x>0)
  H=[[next(c for c in range(r) if v(b,t,c) in mod) for t in range(N)] for b in range(N)]
  for row in H: print(''.join(map(str,row)))
