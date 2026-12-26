"""Generate bounded proofs of the exact 49 finite strip rows, and an isolated
statement-compatible shim for the original module. No source tree is modified."""
import argparse,ast,hashlib,json,re
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--formalization',type=Path,required=True)
p.add_argument('--output-root',type=Path,required=True)
a=p.parse_args();d=a.formalization/'KiwiLean/S0047';o=a.output_root/'KiwiLean/S0047';o.mkdir(parents=True,exist_ok=True)
original=(d/'FiniteStripReconstructionTable.lean').read_text();sources=(d/'FiniteSources.lean').read_text()
rows=ast.literal_eval(original.split('×List ℕ:=',1)[1].split('][a.val]!',1)[0].strip()+']')
catalog=ast.literal_eval(sources.split('private def sourceTable : List (List ℕ) :=',1)[1].split('def finiteSourceRows',1)[0].strip())
assert len(rows)==49 and len(catalog)==55
raw=original[original.index('def stripIndex'):original.index('set_option maxRecDepth')]
prefix='namespace KiwiLean.S0047.FiniteCore.StripAudit\n'
end='\nend KiwiLean.S0047.FiniteCore.StripAudit\n';results={}
def write(n,s):
 (o/(n+'.lean')).write_text(s);results[n]=hashlib.sha256(s.encode()).hexdigest()
write('Middle27StripData','import KiwiLean.S0047.FiniteEvenCoreGeometry\n\n'+prefix+raw+end)
f=lambda xs:'['+','.join(map(str,xs))+']'
groups=[]
for start in range(0,49,6):
 atoms='';keys=[]
 for j in range(start,min(49,start+6)):
  k,c,ds,mid=rows[j];u=catalog[k]+c;v=catalog[j+6];u2=mid+ds
  assert k<j+6 and c and ds and sum(c)+sum(ds)+k==j+6 and sorted(u2,reverse=True)==v
  assert [sum(x>i for x in u) for i in range(max(u))]==mid
  n='row%02d'%j;keys.append(n)
  atoms+=f"""theorem {n} : StripOK {j} := by
  change {k} < {j+6} ∧ 0 < ({f(c)} : List ℕ).sum ∧ 0 < ({f(ds)} : List ℕ).sum ∧
    {k}+10+(({f(c)} : List ℕ).sum+({f(ds)} : List ℕ).sum)={j+6}+10 ∧
    ConjugateTable {f(u)} {f(mid)} ∧ ({f(u2)} : List ℕ).Perm {f(v)}
  refine ⟨by decide,by decide,by decide,by decide,?_,by decide +kernel⟩
  apply short_turn
  decide +kernel

#print axioms {n}
"""
 name='Middle27StripRows%02d'%(start//6);groups.append(name)
 write(name,'import KiwiLean.S0047.Middle27StripData\nimport KiwiLean.S0047.FiniteShortTurn\n\n'+prefix+'set_option maxHeartbeats 1500000\nset_option maxRecDepth 35000\n'+atoms+end)
selector='(fun t : Fin 0 => Fin.elim0 t)'
for j in reversed(range(49)):
 lift='t'+'.succ'*j
 motive=f'(motive := fun t : Fin {49-j} => StripOK ({lift}))'
 selector=f'(Fin.cases {motive} row{j:02d} {selector})'
bind='''theorem all_rows (a : Fin 49) : StripOK a := by
  exact SELECT a

theorem bounded_table : stripTableOK = true := by
  apply List.all_eq_true.mpr
  intro j _
  exact decide_eq_true (all_rows _)

#print axioms all_rows
#print axioms bounded_table
'''.replace('SELECT',selector)
write('Middle27StripAll',''.join('import KiwiLean.S0047.'+x+'\n' for x in groups)+'\n'+prefix+'set_option maxRecDepth 100000\nset_option maxHeartbeats 3000000\n'+bind+end)
old='theorem strip_checked:stripTableOK=true:=by decide +kernel';assert original.count(old)==1
shim=original.replace('import KiwiLean.S0047.FiniteEvenCoreGeometry','import KiwiLean.S0047.Middle27StripAll').replace(old,'''theorem strip_checked:stripTableOK=true:=by
  change StripAudit.stripTableOK=true
  exact StripAudit.bounded_table''')
shdir=a.output_root/'strip49-compat/KiwiLean/S0047';shdir.mkdir(parents=True,exist_ok=True);(shdir/'FiniteStripReconstructionTable.lean').write_text(shim)
(a.output_root/'strip49-provenance.json').write_text(json.dumps({'original':hashlib.sha256(original.encode()).hexdigest(),'sourceTable':hashlib.sha256(sources.encode()).hexdigest(),'compatibleOriginal':hashlib.sha256(shim.encode()).hexdigest(),'isolated':results},indent=2,sort_keys=True)+'\n')
print(f'{len(rows)} exact strips, {len(groups)} checked proof files to replay; canonical replacement written only to separate compat folder.')
