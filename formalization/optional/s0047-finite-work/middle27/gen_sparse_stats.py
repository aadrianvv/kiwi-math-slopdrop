"""Generate small integer checks for the 76 occupied square fibres and 27 class ranges.
Usage from this directory: python gen_sparse_stats.py path/to/KiwiLean/S0047
"""
from sparse27 import data
from gen_sparse27 import fmt
from pathlib import Path
import sys
def emit(D):
 rr,w,s,ds,T,Q,n=data(); keys=sorted(Q); t=set(T); pr='namespace KiwiLean.S0047.Middle27Sparse\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n';end='end KiwiLean.S0047.Middle27Sparse\n';c=(D/'Middle27SparseData.lean')
 dataname='Middle27SparseCensus'
 grp=[]
 for start in range(0,len(keys),8):
  vs=keys[start:start+8];grp.append('['+','.join('('+fmt(tuple(k for k in rr[j] if k>=2))+','+str(Q[j])+')' for j in vs)+']')
 groups=''.join(f'def fibres{i} : List (List ℕ × ℤ) := {v}\n' for i,v in enumerate(grp))
 (D/(dataname+'.lean')).write_text('import KiwiLean.S0047.Middle27SparseData\n'+pr+'''
def active (u : Multiset ℕ) : Bool :=
  decide ((25194 < cap u ∧ Middle27True.eps u ≠ -1) ∨
    51501356673821010807561171901440000 ≤ Middle27True.weight u*(cap (Middle27True.squareType u))^2)

def readWeight (r : List ℕ) := (Middle27True.weight (Middle27True.cutType r):ℤ)*Middle27Single.edgeRow r
def readKey (r : List ℕ) := Middle27True.squareType (Middle27True.cutType r)
def signedCharge (q : Multiset ℕ) := (selected.map (fun r => if readKey r=q then readWeight r else 0)).sum
def proofTest (v : List ℕ × ℤ) : Bool := decide (signedCharge (v.1:Multiset ℕ) = v.2)
def priceTerm (v : List ℕ × ℤ) : ℤ := (cap (v.1:Multiset ℕ):ℤ)*|v.2|
def energyTerm (r : List ℕ) : ℤ := (Middle27True.weight (Middle27True.cutType r):ℤ)*(Middle27Single.edgeRow r)^2
def unseenTerm (r : List ℕ) : ℕ := if want r then 0 else Middle27True.weight (Middle27True.cutType r)*(cap (readKey r))^2
def lowerOK (r : List ℕ) := decide (Middle27True.eps (Middle27True.cutType r) = -1 ∨ -25194 ≤ Middle27Single.edgeRow r)
'''+groups+'def fibres : List (List ℕ × ℤ) := '+' ++ '.join(f'fibres{i}' for i in range(len(grp)))+'\ndef tags := fibres.map (fun v => (v.1:Multiset ℕ))\n'+end)
 for i in range(len(grp)):
  (D/f'Middle27SparseCharges{i:02d}.lean').write_text('import KiwiLean.S0047.'+dataname+'\n'+pr+f'theorem charges_{i} : fibres{i}.all proofTest = true := by decide +kernel\n#print axioms charges_{i}\n'+end)
 (D/'Middle27SparseChargeTotal.lean').write_text(''.join(f'import KiwiLean.S0047.Middle27SparseCharges{i:02d}\n' for i in range(len(grp)))+pr+'theorem all_charges : fibres.all proofTest = true := by\n  simp only [fibres,List.all_append,'+', '.join(f'charges_{i}' for i in range(len(grp)))+', Bool.and_true]\n'+f'theorem charge_total : (fibres.map priceTerm).sum = {n["cancelled_charge_raw"]} := by decide +kernel\ntheorem tags_distinct : tags.Nodup := by decide +kernel\ntheorem tags_cover : selected.all (fun r => decide (readKey r ∈ tags)) = true := by decide +kernel\n#print axioms charge_total\n'+end)
 nrs=range(1,28);footimports=''.join(f'import KiwiLean.S0047.Middle27SparseFoot{k:02d}\n' for k in nrs)
 decomp=' ++ '.join(f'Middle27Single.range27 {k}' for k in nrs)
 parts=' ++ '.join(f'part{k}' for k in nrs)
 (D/'Middle27SparseDistribution.lean').write_text(footimports+'import KiwiLean.S0047.Middle27SparseCensus\n'+pr+f'theorem catalogue_split : Middle27Single.rowsFuel 54 27 27 = {decomp} := by decide +kernel\ntheorem selected_split : selected={parts} := by decide +kernel\n'+'theorem selected_exact : (Middle27Single.rowsFuel 54 27 27).filter want=selected := by\n  rw [catalogue_split,selected_split]\n  simp only [List.filter_append,'+', '.join(f'filter_{i}' for i in nrs)+']\n'+f'theorem known_energy : (selected.map energyTerm).sum = {n["retained_target_energy"]} := by\n  rw [selected_split]\n  simp only [List.map_append,List.sum_append,energyTerm,'+', '.join(f'known_{i}' for i in nrs)+'] <;> decide +kernel\n'+f'theorem unpaid_energy : ((Middle27Single.rowsFuel 54 27 27).map unseenTerm).sum = {n["unread_source_square_energy_upper"]} := by\n  rw [catalogue_split]\n  simp only [List.map_append,List.sum_append,unseenTerm,readKey,'+', '.join(f'unknown_{i}' for i in nrs)+'] <;> decide +kernel\n'+'theorem lower_paid : selected.all lowerOK = true := by decide +kernel\n#print axioms unpaid_energy\n'+end)
 print('square charges',len(keys),'blocks',len(grp))
if __name__=='__main__':emit(Path(sys.argv[1]))
