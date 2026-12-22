# Find Psi(tau) in F2^{r x m} s.t. for all tau != tau': Psi(tau)(tau^tau') !=0 or Psi(tau')(tau^tau') != 0
import sys
from pysat.solvers import Cadical153
m=int(sys.argv[1]); r=int(sys.argv[2]); N=1<<m
top=0
def nv():
  global top; top+=1; return top
p={}
S=Cadical153()
for s in range(r):
  for t in range(N):
    p[s,t,0]=None
    for i in range(m): p[s,t,1<<i]=nv()
    for d in range(1,N):
      if (s,t,d) in p: continue
      i=d.bit_length()-1; d0=d^(1<<i)
      if d0==0: continue
      a=p[s,t,d0]; b=p[s,t,1<<i]; c=nv(); p[s,t,d]=c
      for cl in ([-a,-b,-c],[a,b,-c],[a,-b,c],[-a,b,c]): S.add_clause(cl)
for t in range(N):
  for d in range(1,N):
    t2=t^d
    if t2<t: continue
    S.add_clause([p[s,t,d] for s in range(r)]+[p[s,t2,d] for s in range(r)])
res=S.solve()
print(m,r,res,flush=True)
if res:
  mod=set(x for x in S.get_model() if x>0)
  for t in range(N):
    print(t,[sum((1<<i) for i in range(m) if p[s,t,1<<i] in mod) for s in range(r)])
