"""Emit a finite proof of the exceptional degree 27 signed-square checks.

Input: the printed, sparse source estimates and the previously checked character DAG.
Proofs use only Lean's kernel-normalizing decision procedure; no native_decide.
Run alongside audit27.py and give the directory containing the existing S0047 modules.
"""
import json,re,sys
from pathlib import Path
from ast import literal_eval
from audit27 import audit
D=Path(sys.argv[1])
O=Path(sys.argv[2]); O.mkdir(parents=True,exist_ok=True)
fam='KiwiLean.S0047.'
P='FiniteAtlas27'
key='Middle27'
source=(8,6,4,3,2,2,1,1)
data, totals, mult=audit(source,(2,)*13+(1,))
assert mult==[22705,22660]
# Verify the two-column row by its independent fixed-subset character.
from audit27 import char
for r,x,*_ in data:
 f=[1]+[0]*13
 for k in r:
  for j in range(13,k-1,-1): f[j]+=f[j-k]
 assert char((2,)*13+(1,),r)==(-1)**(27-len(r))*(f[13]-f[12])
look={}
for p in D.glob(P+'Tree*.lean'):
 for name,args in re.findall(r'theorem (pass\w+) : sourceCheck (\[[^\]]+\])',p.read_text()):
  look[tuple(literal_eval(args))]=name
def arr(r): return '['+','.join(map(str,r))+']'
def imports(ls): return '\n'.join('import '+fam+i for i in ls)+'\n'
head='''
/-! Degree 27. The sparse source character and the two exact squared norms
are checked in disjoint lists of conjugacy classes. -/
namespace KiwiLean.S0047.FiniteAtlas27.EdgeLedger
open OAI.Saxl
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
'''
def finish(key):return '\n#print axioms '+key+'\nend\nend KiwiLean.S0047.FiniteAtlas27.EdgeLedger\n'
# Keep each arithmetic reduction bounded. Larger chunks mostly contain only zeros.
# The list enumeration is sorted in exactly the same order as quickPartitionRows.
blocks=[]; group=[]
for cell in data:
 group.append(cell)
 if len(group)>=40 or sum(r[1]!=0 for r in group)>=7:
  blocks.append(group);group=[]
if group:blocks.append(group)
mods=[]
for j in range(0,len(blocks),6):
 mod=key+'Ledger'+str(j//6).zfill(2); mods.append(mod)
 code=imports([P+'Data']+([P+'Tree20'] if any(tuple(r[0]) in look for b in blocks[j:j+6] for r in b) else []))+head
 for i,b in enumerate(blocks[j:j+6],j):
  nam='rows'+str(i)
  code+='\ndef '+nam+' : List (List ℕ) := [\n  '+',\n  '.join(arr(row[0]) for row in b)+']\n'
  checks=[look.get(row[0],'by decide +kernel') for row in b]
  code+='theorem src'+str(i)+' : '+nam+'.all sourceCheck = true := by\n'
  if any(k!='by decide +kernel' for k in checks):
   code+='  simp only ['+nam+', List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]\n'
   code+='  exact '+ ('⟨'+', '.join(checks)+'⟩' if len(checks)>1 else checks[0])+'\n'
  else: code+='  decide +kernel\n'
  for ind,(key2,term) in enumerate([('norm','sourceTerm 27 X'),('pos','finiteEnergyTerm 27 X true'),('neg','finiteEnergyTerm 27 X false')]):
   val=sum(r[ind+2] for r in b)
   code+=f'theorem {key2}{i} : ({nam}.map ({term})).sum = ({val} : ℤ) := by decide +kernel\n'
 code+=finish('neg'+str(min(j+6,len(blocks))-1));(O/(mod+'.lean')).write_text(code)
# Avoid a giant chain of sums in the kernel: each file covers ≤6 blocks. 
seals=[]
for j,mod in enumerate(mods):
 idx=list(range(6*j,min(6*j+6,len(blocks)))); glue=key+'Group'+str(j).zfill(2);seals.append(glue)
 c=imports([mod])+head
 c+=f'\ndef group{j} := '+' ++ '.join(f'rows{i}' for i in idx)+'\n'
 c+=f'theorem gsrc{j} : (group{j}).all sourceCheck = true := by\n  simp only [group{j}, List.all_append, '+', '.join(f'src{i}' for i in idx)+', Bool.and_true]\n'
 for number,(k,te) in enumerate([('norm','sourceTerm 27 X'),('pos','finiteEnergyTerm 27 X true'),('neg','finiteEnergyTerm 27 X false')]):
  val=sum(r[number+2] for i in idx for r in blocks[i])
  c+=f'theorem g{k}{j} : ((group{j}).map ({te})).sum = ({val} : ℤ) := by\n  simp only [group{j}, List.map_append, List.sum_append, '+', '.join(f'{k}{i}' for i in idx)+'] <;> decide +kernel\n'
 c+=finish('gneg'+str(j));(O/(glue+'.lean')).write_text(c)
L=len(mods)
c=imports(seals+[P+'Target','FinitePair21Complete'])+head
c+='\ntheorem exact_cover : quickPartitionRows 27 27 = '+' ++ '.join(f'group{j}' for j in range(L))+' := by decide +kernel\n'
c+='\ntheorem source_all : (quickPartitionRows 27 27).all sourceCheck = true := by\n  rw [exact_cover]\n  simp only [List.all_append, '+', '.join(f'gsrc{j}' for j in range(L))+', Bool.and_true]\n'
c+='\ntheorem norm_all : ((quickPartitionRows 27 27).map (sourceTerm 27 X)).sum = (Nat.factorial 27 : ℤ) := by\n  rw [exact_cover]\n  simp only [List.map_append, List.sum_append, '+', '.join(f'gnorm{j}' for j in range(L))+'] <;> decide +kernel\n'
c+='\ntheorem energy_all (p : Bool) : energy (quickClassCatalogue 27) (classSize 27) (twiceSignedRow p X) = U p := by\n  rw [class_energy_ordered, exact_cover]\n  cases p\n'
for k in ['neg','pos']:
 c+='  · simp only [List.map_append, List.sum_append, '+', '.join(f'g{k}{j}' for j in range(L))+'] <;> decide +kernel\n'
c+='\ntheorem actual_edge : KiwiLean.S0047.FiniteCore.TwentySeven.Edge := edge_of_energy norm_all source_all energy_all\n'
c+='\ntheorem degree_27_optimal (a : Tableau 27 (finiteSource 17)) : OptimalSplitSource a :=\n  FiniteCore.TwentySeven.degree_27_of_edges FiniteCore.Pieces.Rect21.rectangle actual_edge a\n'
c+=finish('degree_27_optimal');(O/(key+'Complete.lean')).write_text(c)
print(len(blocks),'blocks',len(mods),'sections',sum(p.stat().st_size for p in O.glob('Middle27*.lean')),'source bytes')
