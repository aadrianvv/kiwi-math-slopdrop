# Q with H(b,tau)=q_tau(b) quadratic Boolean in b (r'=2).
import sys, itertools
from pysat.solvers import Cadical153
m=int(sys.argv[1]); N=1<<m
top=0
def nv():
  global top; top+=1; return top
S=Cadical153()
TRUE=nv(); S.add_clause([TRUE])
def xor(lits):
  # returns var equal to XOR of lits (vars), lits may be empty
  if not lits: return -TRUE
  cur=lits[0]
  for l in lits[1:]:
    c=nv()
    for cl in ([-cur,-l,-c],[cur,l,-c],[cur,-l,c],[-cur,l,c]): S.add_clause(cl)
    cur=c
  return cur
Q={}
for t in range(N):
  for i in range(m):
    for j in range(i,m): Q[t,i,j]=nv()
def vec(t,d):
  bits=[i for i in range(m) if d>>i&1]
  comps=[]
  for k in range(m):
    lits=[Q[t,i,k] for i in bits if i<k]+[Q[t,k,j] for j in bits if j>k]
    comps.append(xor(lits))
  comps.append(xor([Q[t,i,j] for i in bits for j in bits if i<=j]))
  return comps
def eq_e(v):  # var true iff v == (0..0,1)
  c=nv()
  # c -> each comp correct
  for x in v[:-1]: S.add_clause([-c,-x])
  S.add_clause([-c,v[-1]])
  return c
for t in range(N):
  for d in range(1,N):
    t2=t^d
    if t2<t: continue
    v1=vec(t,d); v2=vec(t2,d)
    v3=[xor([a,b]) for a,b in zip(v1,v2)]
    S.add_clause([eq_e(v1),eq_e(v2),eq_e(v3)])
res=S.solve()
print(m,res,flush=True)
if res:
  mod=set(x for x in S.get_model() if x>0)
  import json
  sol={t:[[int(Q[t,i,j] in mod) if j>=i else 0 for j in range(m)] for i in range(m)] for t in range(N)}
  json.dump(sol,open(f'quad_{m}.json','w'))
