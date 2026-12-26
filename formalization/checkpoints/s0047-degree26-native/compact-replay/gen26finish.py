#!/usr/bin/env python3
"""Generate kernel-only aggregate tests for the actual 2436 partitions."""
from gen26 import *
def nn(x):return '('+str(x)+' : ℤ)'
total=(factorial(26),*U)
# Source+energy blocks can be compiled without the target DAG. Source levels with a
# prior proof are cited by name, never silently re-run.
proved={int(k): i for i in range(16) for k in re.findall(r'theorem pass(\d+) :',(root/f'FiniteAtlas26Tree{i}.lean').read_text())}
def eqs(x):return ','.join(x)
def prepend(rows,fun,pt,other):
 if not rows:return 'by simp'
 terms=[pt(v) for v in rows];return 'by\n  simp only ['+fun+',List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]\n  exact '+ ('⟨'+','.join(terms)+'⟩' if len(terms)>1 else terms[0])
def list_lit(P):return '['+','.join(L(v) for v in P)+']'
ss=8;chunks=[P[i:i+ss] for i in range(0,len(P),ss)]
def write_agg(pref,names,targs):
 txt=''
 for i in names:
  vs=chunks[i]; ss0,ss1,ss2=map(sum,zip(*map(sums,vs))); nstr=str(i)
  if not targs:
   txt+=f'def rows{i} : List (List ℕ) := '+list_lit(vs)+'\n'
   for key,val,term in [('norm',ss0,'sourceTerm 26 X'),('pos',ss1,'finiteEnergyTerm 26 X true'),('neg',ss2,'finiteEnergyTerm 26 X false')]:
    txt+=f'theorem {key}{i} : (rows{i}.map ({term})).sum = '+nn(val)+' := by decide +kernel\n'
  else:
   txt+=f'theorem tr{i} : rows{i}.all targetCheck = true := by\n  unfold targetCheck\n  rw [← fitted_eq]\n  decide +kernel\n'
 return txt
def writebounds():
 for q,i0 in enumerate(range(0,len(chunks),10)):
  ids=range(i0,min(i0+10,len(chunks)))
  nbase(f'FiniteOracle26Norm{q}', ['FiniteAtlas26Data'],write_agg('N',ids,False))
  ans=''
  for i in ids:
   vs=chunks[i];exp=[(u,proved[code(u)]) for u in vs if code(u) in proved]; 
   if exp:
    for j,u in enumerate(vs):
     if code(u) not in proved:
      ans+=f'private theorem spare{i}x{j} : sourceCheck {L(u)} = true := by decide +kernel\n'
    def term(v):
     if code(v) in proved:return 'FiniteAtlas26.pass'+str(code(v))
     return f'spare{i}x{vs.index(v)}'
    ans+=f'theorem src{i} : rows{i}.all sourceCheck = true := '+ prepend(vs,f'rows{i}',term,False)+'\n'
   else:ans+=f'theorem src{i} : rows{i}.all sourceCheck = true := by decide +kernel\n'
  high=max([-1]+[proved[code(u)] for i in ids for u in chunks[i] if code(u) in proved])
  nbase(f'FiniteOracle26Source{q}',[f'FiniteOracle26Norm{q}']+([f'FiniteAtlas26Tree{high}'] if high>=0 else []),ans)
  # Majority of targets need only identity and a 3-cycle. Avoid importing the heavy table
  # for partitions where direct recursion has bounded work.
  txt=''
  for i in ids:
   vs=chunks[i];requests=[(trans(v) if len(v)>v[0] else v,c) for v in vs if not exempt(v) for c,_,_,_ in order[:lim[code(v)]]]
   hard=any(cost(u,c)>20 for u,c in requests)
   proof='by\n  unfold targetCheck\n  rw [← fitted_eq]\n  decide +kernel' if hard else 'by decide +kernel'
   txt+=f'theorem tr{i} : rows{i}.all targetCheck = true := '+proof+'\n'
  nbase(f'FiniteOracle26Target{q}',[f'FiniteOracle26Norm{q}']+(['FiniteOracle26Correct'] if 'fitted_eq' in txt else []),txt)
 ids=range(len(chunks));groups=(len(chunks)+9)//10;rootnames=[f'FiniteOracle26Norm{i}' for i in range(groups)]
 # Two-level finite row decomposition to keep proof terms within kernel limits.
 levels=[];pre='';cover=[];proof=''
 for q,i0 in enumerate(range(0,len(chunks),10)):
  idsq=list(range(i0,min(i0+10,len(chunks)))); body=' ++ '.join(f'rows{i}' for i in idsq);pre+=f'def slab{q} : List (List ℕ) := {body}\n';levels.append(len(idsq));cover.append(f'slab{q}')
 pre+='\ntheorem cover : quickPartitionRows 26 26 = '+' ++ '.join(cover)+' := by decide +kernel\n'
 nbase('FiniteOracle26Cover',rootnames,pre)
 for q,i0 in enumerate(range(0,len(chunks),10)):
  idsq=list(range(i0,min(i0+10,len(chunks))));ans=''
  for head,term,init in [('norm','sourceTerm 26 X',0),('pos','finiteEnergyTerm 26 X true',1),('neg','finiteEnergyTerm 26 X false',2)]:
   val=sum(sums(v)[init] for i in idsq for v in chunks[i]);facts=','.join(f'{head}{i}' for i in idsq)
   ans+=f'theorem s{head}{q} : (slab{q}.map ({term})).sum = {nn(val)} := by\n  simp only [slab{q},List.map_append,List.sum_append,{facts}]\n  decide +kernel\n'
  for head,term in [('src','sourceCheck'),('tr','targetCheck')]:
   facts=','.join(f'{head}{i}' for i in idsq)
   ans+=f'theorem s{head}{q} : slab{q}.all {term} = true := by\n  simp only [slab{q},List.all_append,{facts},Bool.and_true]\n'
  nbase(f'FiniteOracle26Slab{q}', ['FiniteOracle26Cover',f'FiniteOracle26Source{q}',f'FiniteOracle26Target{q}'],ans)
 g=range(groups);slabs=[f'FiniteOracle26Slab{q}' for q in g]
 def ss(h):return ','.join(f's{h}{q}' for q in g)
 text0=''
 text0+='theorem allsrc : (quickPartitionRows 26 26).all sourceCheck = true := by\n  rw [cover]\n  simp only [List.all_append,'+ss('src')+',Bool.and_true]\n'
 text0+='theorem alltarget : (quickPartitionRows 26 26).all targetCheck = true := by\n  rw [cover]\n  simp only [List.all_append,'+ss('tr')+',Bool.and_true]\n'
 text0+='theorem allnorm : ((quickPartitionRows 26 26).map (sourceTerm 26 X)).sum = (Nat.factorial 26 : ℤ) := by\n  rw [cover]\n  simp only [List.map_append,List.sum_append,'+ss("norm")+']\n  decide +kernel\n'
 text0+='theorem allenergy (p : Bool) : energy (quickClassCatalogue 26) (classSize 26) (twiceSignedRow p X) = U p := by\n  rw [class_energy_ordered,cover]\n  cases p\n  · simp only [List.map_append,List.sum_append,'+ss('neg')+',U]\n    decide +kernel\n  · simp only [List.map_append,List.sum_append,'+ss('pos')+',U]\n    decide +kernel\n'
 nbase('FiniteOracle26ClassVerified',slabs,text0)
if __name__=='__main__':writebounds()
