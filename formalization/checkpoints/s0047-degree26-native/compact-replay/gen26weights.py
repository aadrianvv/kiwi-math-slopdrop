#!/usr/bin/env python3
"""Isolate finite class arithmetic from the large proof-theoretic import cone.
Bodies are exact excerpts from the pinned canonical definitions. Final wrappers
are checked by definitional equality, so changing an excerpt cannot replace
a canonical mathematical quantity."""
from gen26 import *
def block(path,start,end):return (root/(path+'.lean')).read_text().split(start,1)[1].split(end,1)[0].join((start,'' )).strip()
def rowsstem(path,name,following):return block(path,'def '+name,following)
def wrap(txt):
 return '\n'.join(['import Mathlib.GroupTheory.Perm.Centralizer','import Mathlib.Data.List.Sort','','namespace KiwiLean.S0047.FiniteAtlas26.NativeWeights','open Finset','noncomputable section','set_option maxHeartbeats 0','set_option maxRecDepth 35000','',txt,'end','end KiwiLean.S0047.FiniteAtlas26.NativeWeights',''])
def rawdefs():
 xs=[rowsstem('FiniteTenTable','tenPartCode','private def rankBits10'),rowsstem('SpectralHint','hintSearch','end KiwiLean.S0047'),rowsstem('FiniteTenPairing','insertionDesc','theorem insertionDesc_eq'),rowsstem('PackedEnumeration','rowsFuel','theorem rowsFuel_sufficient'),rowsstem('PackedEnumeration','quickPartitionRows','theorem quickPartitionRows_eq'),rowsstem('ClassSum','classSize','def cycleRep'),rowsstem('RowClasses','rowCutType','def rowClassCatalogue'),rowsstem('CyclePower','reducedPowerPiece','private theorem cycle_factor_power_order'),rowsstem('SpechtCertificate','twiceSignedRow','/--'),rowsstem('FiniteSourceNorm','sourceTerm','def sourceHint'),rowsstem('FiniteClassListEnergy','finiteEnergyTerm','theorem class_energy_ordered'),rowsstem('FiniteAtlas26Data','X (u','def limit')]
 (out/'FiniteOracle26NativeWeights.lean').write_text(wrap('\n\n'.join(xs)))
def makeW():
 rawdefs()
 allrows=[P[j:j+8] for j in range(0,len(P),8)];groups=(len(allrows)+9)//10
 for q in range(groups):
  groupsrc=out/f'FiniteOracle26Norm{q}.lean'
  body=groupsrc.read_text().split('set_option maxRecDepth 35000\n',1)[1].rsplit('\nend\nend ',1)[0]
  pre=wrap(body).replace('import Mathlib.GroupTheory.Perm.Centralizer\nimport Mathlib.Data.List.Sort','import KiwiLean.S0047.FiniteOracle26NativeWeights')
  (out/f'FiniteOracle26WeightBatch{q}.lean').write_text(pre)
  bridges=''
  for j in range(q*10,min(q*10+10,len(allrows))):
   vs=allrows[j];vsums=tuple(map(sum,zip(*map(sums,vs))))
   bridges+=f'abbrev rows{j} := NativeWeights.rows{j}\n'
   for i,(tag,term) in enumerate([('norm','sourceTerm 26 X'),('pos','finiteEnergyTerm 26 X true'),('neg','finiteEnergyTerm 26 X false')]):
    bridges+=f'theorem {tag}{j} : (rows{j}.map ({term})).sum = ({vsums[i]} : ℤ) := NativeWeights.{tag}{j}\n'
  nbase(f'FiniteOracle26Norm{q}', ['FiniteAtlas26Data',f'FiniteOracle26WeightBatch{q}'],bridges)
 body=''
 for q in range(groups):body+=f'def slab{q} := '+' ++ '.join(f'rows{j}' for j in range(q*10,min(q*10+10,len(allrows))))+'\n'
 body+='\ntheorem cover : quickPartitionRows 26 26 = '+' ++ '.join(f'slab{q}' for q in range(groups))+' := by decide +kernel\n'
 for q in range(groups):
  rr=range(q*10,min(q*10+10,len(allrows)));vals=tuple(map(sum,zip(*(sums(v) for j in rr for v in allrows[j]))))
  for i,(tag,term) in enumerate([('norm','sourceTerm 26 X'),('pos','finiteEnergyTerm 26 X true'),('neg','finiteEnergyTerm 26 X false')]):
   body+=f'theorem s{tag}{q} : (slab{q}.map ({term})).sum = ({vals[i]} : ℤ) := by\n  simp only [slab{q},List.map_append,List.sum_append,'+','.join(f'{tag}{j}' for j in rr)+']\n  decide +kernel\n'
 for tag,term,target in [('norm','sourceTerm 26 X','(Nat.factorial 26 : ℤ)'),('pos','finiteEnergyTerm 26 X true','U true'),('neg','finiteEnergyTerm 26 X false','U false')]:
  body+=f'theorem complete_{tag} : ((quickPartitionRows 26 26).map ({term})).sum = {target} := by\n  rw [cover]\n  simp only [List.map_append,List.sum_append,'+','.join(f's{tag}{q}' for q in range(groups))+']\n  decide +kernel\n'
 body+='\n#print axioms complete_norm\n#print axioms complete_pos\n#print axioms complete_neg\n'
 text=wrap(body).replace('import Mathlib.GroupTheory.Perm.Centralizer\nimport Mathlib.Data.List.Sort','\n'.join(f'import KiwiLean.S0047.FiniteOracle26WeightBatch{q}' for q in range(groups)))
 (out/'FiniteOracle26WeightsComplete.lean').write_text(text)
if __name__=='__main__':makeW()
