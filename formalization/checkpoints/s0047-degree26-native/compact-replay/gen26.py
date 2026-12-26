#!/usr/bin/env python3
"""Materialize deterministic, independently integer-checked degree-26 certificates.
The generated Lean proofs will re-evaluate all numeric assertions in the kernel.
No computed values are assumed as axioms."""
import ast,os,sys,math,re,time,collections
from pathlib import Path
from functools import lru_cache,reduce
from itertools import accumulate
from math import factorial,prod
root=Path(os.environ['KIWI_FORMALIZATION'])/'KiwiLean/S0047'
out=Path(os.environ['KIWI_CERT_OVERLAY'])/'KiwiLean/S0047';out.mkdir(parents=True,exist_ok=True)
n=26; src=(7,6,4,4,2,2,1); meta=(root/'FiniteAtlas26Data.lean').read_text()
xvals=dict(ast.literal_eval(re.search(r'^def X.*? #(.+?) \(insertionDesc u\)',meta,re.M)[1]))
lim=dict(ast.literal_eval(re.search(r'^def limit.*? #(.+?) v\)\.toNat',meta,re.M)[1]))
order=[(tuple(ast.literal_eval(c)),int(w),int(a),int(b)) for c,w,a,b in re.findall(r'⟨(\[[\d,]+\]),(-?\d+),(-?\d+),(-?\d+)⟩',meta)]
U=tuple(int(i) for i in re.search(r'def U .*? if p then (\d+) else (\d+)',meta).groups())
def code(u):return sum(1<<(i-1) for i in accumulate(u))
def part(n,k):
 if n==0:yield ()
 for j in range(1,min(n,k)+1):
  for tail in part(n-j,j): yield (j,)+tail
P=list(part(26,26));assert len(P)==2436
def wgt(c):return factorial(26)//prod(k**a*factorial(a) for k,a in collections.Counter(c).items())
def X(c):return xvals.get(code([z for z in c if z>1]),0)
def sq(c):return tuple(sorted([x for k in c for x in ((k//2,k//2) if k%2==0 else (k,))],reverse=True))
def sums(c):
 w=wgt(c);z=X(c);s=X(sq(c));return (w*z*z,w*(z*z+s)**2,w*(z*z-s)**2)
assert tuple(map(sum,zip(*map(sums,P))))==(factorial(26),*U)
@lru_cache(None)
def geom(u,k):
 L=len(u);r=u+(0,); Z=[]
 for a in range(L):
  for b in range(a,L):
   d=r[a]+b-a-k
   if r[b+1]<=d<r[b]:
    v=tuple(i for i in u[:a]+tuple(x-1 for x in u[a+1:b+1])+(d,)+u[b+1:] if i>0)
    assert sum(v)==sum(u)-k and all(a>=b for a,b in zip(v,v[1:]))
    Z.append((v,(-1)**(b-a)))
 return Z
@lru_cache(None)
def dim(v):return factorial(sum(v))//prod(v[i]-j+sum(w>j for w in v)-i-1 for i in range(len(v)) for j in range(v[i]))
@lru_cache(None)
def val(u,c):
 if not c or c[0]==1:return dim(u)
 return sum(sign*val(v,c[1:]) for v,sign in geom(u,c[0]))
@lru_cache(None)
def cost(u,c):
 if sum(c)<=10:return 1
 if c[0]==1:return max(1,sum(u)//12)
 return 1+sum(cost(v,c[1:]) for v,_ in geom(u,c[0]))
for c in P:
 if X(c)!=0:assert X(c)==val(src,c)
def exempt(v):return len(v)<=6 or len(v)>=23 or v[0]>=max(2,v[1])+4 or v[0]==1
def trans(v):return tuple(sum(y>j for y in v) for j in range(v[0]))
need=collections.Counter();neededtarget=0
for c in P:
 if X(c):need[src,c]+=1
for v in P:
 if exempt(v):continue
 cut=order[:lim[code(v)]]
 u=trans(v) if len(v)>v[0] else v
 sx,sy,corrA,corrB=0,0,0,0; exA,exB=0,0
 for c,w,A,B in cut:
  z=val(u,c)*((-1)**(26+len(c)) if u!=v else 1);need[u,c]+=1
  corrA+=w*A*z;corrB+=w*B*z;sy+=w*z*z;exA+=w*A*A;exB+=w*B*B
 assert corrA>0 and corrB>0 and (U[0]-exA)*(factorial(26)-sy)<corrA*corrA and (U[1]-exB)*(factorial(26)-sy)<corrB*corrB
 neededtarget+=1
# Cache just the nontrivial expensive nodes; fallback is the honest evaluator.
# The cheap remainders incur bounded work, including any terminal lookups.
nodes=set();hits=collections.Counter()
def visit(u,c):
 hits[u,c]+=1
 if (u,c) in nodes:return
 nodes.add((u,c))
 if sum(c)>10 and c[0]>1:
  for v,_ in geom(u,c[0]): visit(v,c[1:])
for u,c in need:visit(u,c)
print('INTEGER VERIFY',len(P),'class norm and energy',len(xvals),'nonzero source,',neededtarget,'target prefixes;',len(need),'unique queries and',len(nodes),'DAG states',flush=True)
B=64;cutcost=8
chosen=sorted((u,c) for (u,c) in nodes if cost(u,c)>cutcost)
def rowsCode(u):return reduce(lambda x,z:x*128+z,u,1)
def key(u,c):
 a,b=rowsCode(u),rowsCode(c)
 return b*b+a if a<b else a*a+a+b
def bucket(u,c):return ((code(u)*113+code(c)*727)%4093)%B
def L(v):return '['+','.join(map(str,v))+']'
def nbase(name,imports,body,space='FiniteAtlas26.Cert'):
 (out/(name+'.lean')).write_text(''.join(f'import KiwiLean.S0047.{i}\n' for i in imports)+'\nnamespace KiwiLean.S0047.'+space+'\nopen OAI.Saxl\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'+body+'\nend\nend KiwiLean.S0047.'+space+'\n')
def make():
 bs={i:[] for i in range(B)}
 for u,c in chosen:bs[bucket(u,c)].append((u,c))
 print('cache size',len(chosen),'buckets',min(map(len,bs.values())),max(map(len,bs.values())),flush=True)
 for group in range(8):
  txt=''
  for i in range(group*8,group*8+8):
   nodesi=sorted(bs[i],key=lambda t:key(*t));txt+=f'def tab{i} : Array MNEntry := #[\n'+',\n'.join(f'  ⟨{L(u)},{L(c)},{val(u,c)},{key(u,c)}⟩' for u,c in nodesi)+']\n\n'
  nbase(f'FiniteOracle26Rows{group}', ['FiniteEndpointOracle'],txt)
 txt='def table : ℕ → Array MNEntry\n'+''.join(f'  | {i} => tab{i}\n' for i in range(B))+'  | _ => #[]\n\n'
 txt+=f'def bucket (u c : List ℕ) := ((tenPartCode u * 113 + tenPartCode c * 727) % 4093) % {B}\n\ndef cache : MNCache := fun u c => indexedMN (table (bucket u c)) 11 u c\n\ndef fitted := EndpointOracle.read cache\ndef good (e : MNEntry) : Bool := decide (EndpointOracle.step fitted e.shape e.cycles = e.value)\n'
 nbase('FiniteOracle26Tables',[f'FiniteOracle26Rows{i}' for i in range(8)],txt)
 # Avoid an aggregate large kernel reduction. Check each group of eight entries separately.
 for i in range(B):
  a=sorted(bs[i],key=lambda t:key(*t));tab='tab'+str(i);k=max(1,(len(a)+7)//8)
  txt=''
  for t in range(k):
   txt+=f'private theorem block{t} : (({tab}.toList.drop {8*t}).take 8).all good = true := by decide +kernel\n'
  # Case split with list hierarchy: general list of dependent slice checks
  txt+= f'\ntheorem valid{i} : {tab}.toList.all good = true := by\n'
  txt+=f'  have h : {tab}.toList = '+' ++ '.join(f'(({tab}.toList.drop {8*t}).take 8)' for t in range(k))+' := by decide +kernel\n'
  txt+='  rw [h]\n' if k>1 else '  exact h ▸ block0\n'
  if k>1: txt+='  simp only [List.all_append,'+','.join('block'+str(t) for t in range(k))+',Bool.and_true]\n'
  # h ▸ block0 orientation is wrong if dependent, hence explicit congrArg for singleton
  if k==1:txt=txt.replace('  exact h ▸ block0\n','  exact (congrArg (fun l => l.all good) h).trans block0\n')
  nbase(f'FiniteOracle26Checked{i}',['FiniteOracle26Tables'],txt)
 txt='theorem fitted_eq : fitted = directEndpoint := by\n  apply EndpointOracle.read_eq\n  intro u c z hz\n  obtain ⟨e,he,h1,h2,h3⟩ := indexedMN_cited (table (bucket u c)) 11 hz\n  have allgood : (table (bucket u c)).toList.all good = true := by\n    have hb : bucket u c < 64 := Nat.mod_lt _ (by decide)\n    generalize bucket u c = j at hb ⊢\n    interval_cases j\n'
 for i in range(B):txt+=f'    · exact valid{i}\n'
 txt+='  have ok := of_decide_eq_true (List.all_eq_true.mp allgood e (by simpa using he))\n  simpa only [h1,h2,h3] using ok\n\n#print axioms fitted_eq\n'
 nbase('FiniteOracle26Correct',[f'FiniteOracle26Checked{i}' for i in range(B)],txt)
if __name__=='__main__':make()
