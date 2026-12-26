"""Audit all true leaves by a different character formula and every authentic signed semigroup edge.
No imports from the search program. The character is Jacobi--Trudi plus labelled cycle assignments,
not Murnaghan--Nakayama. Exact integers throughout. This is supplementary to the native Lean audit."""
import argparse,ast,collections,functools,hashlib,itertools,json,math,re,time
from pathlib import Path
C=collections.Counter;cache=functools.cache
@cache
def parts(n,k):
 return ((),) if n==0 else tuple((i,)+u for i in range(1,min(n,k)+1) for u in parts(n-i,i))
@cache
def trans(a):return tuple(sum(y>x for y in a) for x in range(max(a,default=0)))
@cache
def assigned(cycles,bins):
 if not cycles:return int(not any(bins))
 r=cycles[0];b=tuple(bins);ans=0
 for j,m in enumerate(b):
  if m>=r:ans+=assigned(cycles[1:],tuple(sorted(b[:j]+(m-r,)+b[j+1:])))
 return ans
@cache
def char(lam,cycles):
 n=sum(lam);assert n==sum(cycles)
 if len(trans(lam))<len(lam):return (-1)**(n-len(cycles))*char(trans(lam),cycles)
 l=len(lam);v=0
 for perm in itertools.permutations(range(l)):
  bins=tuple(lam[i]-i+perm[i] for i in range(l))
  if min(bins,default=0)<0:continue
  inv=sum(x>y for i,x in enumerate(perm) for y in perm[i+1:]);v+=(-1)**inv*assigned(cycles,tuple(sorted(bins)))
 return v
@cache
def centralizer(t):return math.prod(k**v*math.factorial(v) for k,v in C(t).items())
@cache
def square(t):return tuple(sorted([v for j in t for v in ((j,) if j%2 else (j//2,j//2))],reverse=True))
@cache
def signed(s,columns):
 n=sum(s);N=math.factorial(n);v=trans(columns);u=w=0
 for t in parts(n,n):
  z=N//centralizer(t);y=char(v,t);u+=z*(char(s,t)**2)*y;w+=z*char(s,square(t))*y
 assert (u+w)%(2*N)==(u-w)%(2*N)==0
 return (u+w)//(2*N),(u-w)//(2*N)
def check(path,dag):
 D=dag['nodes'];targets=dag['targets'];U={};d=path/'KiwiLean/S0047';B=''.join((d/f'Middle27SlimBlock{k}.lean').read_text() for k in (2,6))
 for name,x,y in re.findall(r'(?m)^theorem band_ok(\d+) : checked (\d+) (\d+) band\1 = true',B):
  x,y=int(x),int(y);rr=[(x,y)+t for t in parts(27-x-y,y) if len(t)>=5]
  H=ast.literal_eval(re.search(rf'(?ms)^def band{name} : List Hint := (\[.*?\])\s*\ntheorem band_',B)[1]);assert len(rr)==len(H)
  U.update({(name,j):row for j,(row,h) in enumerate(zip(rr,H)) if h[0]==1})
 assert len(U)==len(set(U.values()))==len(targets)==446
 for i,z in enumerate(D):
  assert z['id']==i
  s=tuple(z['source']);c=tuple(z['columns']);assert s==tuple(sorted(s,reverse=True)) and c==tuple(sorted(c,reverse=True)) and min(s+c)>0 and sum(s)==sum(c)
  p=z['symmetric']
  if z['kind']=='direct':
   v=signed(s,c);assert list(v)==z['trueMultiplicities'] and v[int(not p)]>0
  else:
   assert z['kind']=='step' and z['left']<i and z['right']<i
   l=D[z['left']];r=D[z['right']];a=tuple(z['actualLeftSource']);b=tuple(z['actualRightSource'])
   assert tuple(l['source']) in (a,trans(a)) and tuple(r['source']) in (b,trans(b))
   w=tuple(sorted(a+b,reverse=True));assert (trans(w) if z['conjugateResult'] else w)==s
   assert c==tuple(sorted(l['columns']+r['columns'],reverse=True)) and p==(l['symmetric']==r['symmetric'])
 S=(8,6,4,3,2,2,1,1)
 for e in targets:
  r=U.pop((e['originalBand'],e['originalOffset']));assert r==tuple(e['targetRow'])
  for id,sg in [(e['positiveNode'],True),(e['negativeNode'],False)]:
   z=D[id];assert tuple(z['source'])==S and tuple(z['columns'])==trans(r) and sg==z['symmetric']
 assert not U
 leaves=[z for z in D if z['kind']=='direct'];b=max(sum(z['source']) for z in leaves if len(z['columns'])>1)
 return {'target_rows':len(targets),'independent_class_formula':'Jacobi-Trudi determinant of Young permutation characters, evaluated by labelled cycle assignment','signed_root_occurrences':len(targets)*2,'nodes':len(D),'signed_leaves':len(leaves),'binary_semigroup_nodes':len(D)-len(leaves),'max_noncolumn_leaf_degree':b,'single_column_leaves':sum(len(z['columns'])==1 for z in leaves)}
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('--worktree',required=True,type=Path);a=p.parse_args();f=a.worktree/'optimized-446-routes-independent.json';d=json.loads(f.read_text());r=check(a.worktree,d);r['raw_table_sha256']=hashlib.sha256(f.read_bytes()).hexdigest();print(r);(a.worktree/'independent-446-receipt.json').write_text(json.dumps(r,sort_keys=True,indent=2)+'\n')
