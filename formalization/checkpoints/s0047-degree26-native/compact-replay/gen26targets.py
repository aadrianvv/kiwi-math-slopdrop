#!/usr/bin/env python3
"""Replay the numerical prefix inequalities before the canonical signed-Specht linkage.
Source columns, limits, signs, excluded range and class coefficients come literally from
the canonical data. No normalization assumes these printed coefficients are genuine."""
from gen26 import *
def span(f,start,stop):return (root/(f+'.lean')).read_text().split(start,1)[1].split(stop,1)[0].join((start,'')).strip()
def pre(mods):return ''.join('import KiwiLean.S0047.'+q+'\n' for q in mods)+'\nnamespace KiwiLean.S0047.FiniteAtlas26.NativeTargets\nopen NativeChars (readRow)\nopen NativeWeights (rowCutType)\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n'
end='\nend\nend KiwiLean.S0047.FiniteAtlas26.NativeTargets\n'
def run():
 d=[span('FiniteShortPrefix','def turnedRows','theorem turnedRows_eq'),span('PrefixPairDataCore','def rowNeedsBoth','def prefixAt'),span('FiniteListCertificate','structure Entry','def Entry.Valid'),span('FiniteListCertificate','def Entry.value','def Checked'),span('FiniteListCertificate','def listGood','theorem list_good'),span('FiniteOffPrefix','def sixOffCheck','theorem narrow_of_six_off'),span('FiniteAtlas26Data','def source :','def order'),span('FiniteAtlas26Data','def limit (','theorem source_rows')]
 d[3]=d[3].replace('F : RowEvaluator','F : NativeChars.RowEvaluator')
 d[4]=d[4].replace('F : RowEvaluator','F : NativeChars.RowEvaluator')
 d[-1]=d[-1].replace('hintValue','NativeWeights.hintValue')
 s=pre(['FiniteOracle26Tables','FiniteOracle26NativeWeights'])+'\n\n'.join(d)+'''
def sourceCheck (v : List ℕ) : Bool :=
  let x := NativeWeights.X (rowCutType v)
  decide (x = 0) || decide (x = NativeChars.fitted source v)

def targetCheck := sixOffCheck 26 4 (listCheck 26 NativeChars.fitted NativeWeights.U entries limit)
'''+end
 (out/'FiniteOracle26NativeInputs.lean').write_text(s)
 groups=(len(P)+79)//80
 for q in range(groups):
  ids=range(q*10,min(q*10+10,(len(P)+7)//8))
  s=pre(['FiniteOracle26NativeInputs',f'FiniteOracle26WeightBatch{q}'])
  for i in ids:
   s+=f'\ntheorem src{i} : NativeWeights.rows{i}.all sourceCheck = true := by decide +kernel\n'
   s+=f'theorem tr{i} : NativeWeights.rows{i}.all targetCheck = true := by decide +kernel\n'
  (out/f'FiniteOracle26InputBatch{q}.lean').write_text(s+end)
  for part,tag,pred,bridge in [('Source','src','sourceCheck','source_to_numeric'),('Target','tr','targetCheck','target_to_numeric')]:
   body='\n'.join(f'theorem {tag}{i} : rows{i}.all {pred} = true := by\n  rw [{bridge}]\n  exact NativeTargets.{tag}{i}\n' for i in ids)
   nbase(f'FiniteOracle26{part}{q}', ['FiniteOracle26InputBridge',f'FiniteOracle26Norm{q}',f'FiniteOracle26InputBatch{q}'],body)
 txt='''import KiwiLean.S0047.FiniteOracle26Correct
import KiwiLean.S0047.FiniteOracle26NativeInputs
import KiwiLean.S0047.FiniteAtlas26Data

namespace KiwiLean.S0047.FiniteAtlas26.Cert
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000

def convert (e : NativeTargets.Entry) : FiniteCore.Entry :=
  ⟨e.rows,e.weight,e.sym,e.alt⟩

theorem converted_entries : NativeTargets.entries.map convert = entries := by rfl

theorem converted_good (L : List NativeTargets.Entry) (v : List ℕ) (p : Bool) :
    FiniteCore.listGood 26 fitted U (L.map convert) v p =
    NativeTargets.listGood 26 NativeChars.fitted NativeWeights.U L v p := by
  simp only [FiniteCore.listGood,NativeTargets.listGood,List.map_map]
  rfl

theorem converted_check (L : List NativeTargets.Entry) (v : List ℕ) :
    FiniteCore.listCheck 26 fitted U (L.map convert) limit v =
    NativeTargets.listCheck 26 NativeChars.fitted NativeWeights.U L NativeTargets.limit v := by
  simp only [FiniteCore.listCheck,NativeTargets.listCheck,← List.map_take,converted_good]
  rfl

theorem source_to_numeric : sourceCheck = NativeTargets.sourceCheck := by
  unfold sourceCheck sourceHint NativeTargets.sourceCheck
  rw [← fitted_eq]
  rfl

theorem target_to_numeric : targetCheck = NativeTargets.targetCheck := by
  funext v
  unfold targetCheck NativeTargets.targetCheck
  rw [← fitted_eq, ← converted_entries]
  change (if v.length ≤ 6 ∨ 26 ≤ v.length+3 ∨ max 2 (readRow v 1)+4 ≤ readRow v 0
      then true else _) = (if _ then true else _)
  split
  · rfl
  · exact converted_check NativeTargets.entries v

#print axioms target_to_numeric
end
end KiwiLean.S0047.FiniteAtlas26.Cert
'''
 (out/'FiniteOracle26InputBridge.lean').write_text(txt)
if __name__=='__main__':run()
