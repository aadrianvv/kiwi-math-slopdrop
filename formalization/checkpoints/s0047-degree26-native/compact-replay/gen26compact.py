#!/usr/bin/env python3
"""Short, degree-specific link of the existing numerical n=26 certificates to actual
Specht multiplicities. Import the original checked boundary providers, not the
unrelated all-degree progress statements bundled in FiniteAtlasSix/FiniteDonorInduction."""
from pathlib import Path
import os
canon=Path(os.environ["KIWI_FORMALIZATION"])/'KiwiLean/S0047'
out=Path(os.environ["KIWI_CERT_OVERLAY"])/'KiwiLean/S0047'
def src(name):return (canon/(name+'.lean')).read_text()
def extract(name,a,b):return a+src(name).split(a,1)[1].split(b,1)[0].strip('\n')+'\n'
def write(name,s): (out/(name+'.lean')).write_text(s)
def hdr(mods,space,q=''):return ''.join('import KiwiLean.S0047.'+s+'\n' for s in mods)+'\nnamespace KiwiLean.S0047.'+space+'\n'+q+'\nnoncomputable section\nset_option maxHeartbeats 0\nset_option maxRecDepth 35000\n\n'
def foot(space):return '\nend\nend KiwiLean.S0047.'+space+'\n'
def make():
 ns='FiniteCore.CompactAtlas26'
 s=hdr(['FinitePairWidth','FinitePairHook','FiniteCornerHook','FiniteThirdAltWidth','FiniteThirdMixedWidth'],ns,'open OAI.Saxl CriticalHook YoungDiagram Shape')
 s+='/-! Same local two-/three-box boundary proofs as the all-degree catalogue.\nThese need no induction over degrees and no six-row enumerator. -/\n'
 s+=extract('FinitePairTall','theorem finite_pair_tall','theorem base22').replace('theorem finite_pair_tall','theorem local_pair_tall')+'\n'
 s+=extract('FiniteThirdTall','theorem finite_third_tall','def FourOffResidual').replace('theorem finite_third_tall','theorem local_third_tall').replace('exact finite_pair_tall','exact local_pair_tall')
 s+='\n#print axioms local_third_tall\n'+foot(ns);write('Finite26ScopedTall',s)
 s=hdr(['FiniteTripleComplete','FiniteFourLower','FiniteFiveLowFirst','FiniteSixClosed26'],ns,'open OAI.Saxl CriticalHook YoungDiagram Shape')
 s+='''/-- The actual 3, 4, 5 and 6 row boundary at degree 26. -/
theorem local_low {μ : YoungDiagram} (t : Tableau 26 μ)
    (lo : 3 ≤ μ.colLen 0) (hi : μ.colLen 0 ≤ 6)
    (thin : μ.rowLen 0 < max 2 (μ.rowLen 1)+4) : Both (finiteSource 16) μ := by
  have th : μ.rowLen 0 < max 2 (μ.rowLen 1)+stripGap 10 := by
    rwa [show stripGap 10 = 4 by decide +kernel]
  by_cases three : μ.colLen 0 = 3
  · exact triple_complete 10 (by decide) t three th
  by_cases four : μ.colLen 0 = 4
  · exact four_lower_indices 10 (by decide) t four th
  by_cases five : μ.colLen 0 = 5
  · exact fiveAt26 t five thin
  exact sixAt26 t (by omega) thin

#print axioms local_low
'''+foot(ns);write('Finite26ScopedLow',s)
 ns='FiniteAtlas26.Compact'
 q='open OAI.Saxl OAI.Saxl.Columns YoungDiagram Shape Finset FiniteCore'
 s=hdr(['Finite26ScopedTall','Finite26ScopedLow','FiniteStripPrefix'],ns,q)
 s+=extract('FiniteOffPrefix','def sixOffCheck','theorem narrow_of_six_off')+'\n'
 s+='''/-- The exact scope of the n=26 numerical file; every skipped shape is discharged
by the actual finite packet or tall-edge theorem, rather than a numerical assumption. -/
attribute [local irreducible] finiteSource finiteSourceRows signedMultiplicity in
theorem narrow_of_checks
    (F : RowEvaluator) (hF : RowEvaluatorCorrect 26 F)
    (X : Multiset ℕ → ℤ) (U : Bool → ℤ) (order : List (Multiset ℕ)) (limit : List ℕ → ℕ)
    (hX : ∀ u ∈ quickClassCatalogue 26, X u = F (finiteSource 16).rowLens (quickFullRows 26 u))
    (hU : ∀ p, energy (quickClassCatalogue 26) (classSize 26) (twiceSignedRow p X) = U p)
    (ho : ∀ u ∈ order, u ∈ quickClassCatalogue 26)
    (hk : (quickPartitionRows 26 26).all
      (sixOffCheck 26 4 (shortPairCheck 26 F X U order limit)) = true) :
    Narrow 16 4 := by
  intro a μ t hreq height thin
  by_cases low : μ.colLen 0 ≤ 6
  · have H := FiniteCore.CompactAtlas26.local_low t height low thin
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  by_cases hook : 23 ≤ μ.colLen 0
  · have H := FiniteCore.CompactAtlas26.local_third_tall (i := 16) (by decide) t hreq hook
    exact ⟨(H true).2 _ _ t,(H false).2 _ _ t⟩
  let n := 26
'''
 orig=src('FiniteOffPrefix').split('  let n := i.val+10\n',1)[1].split('\n#print axioms',1)[0]
 s+=orig.replace('i.val+10','26').replace('hF.genuine hN','hF.genuine le_rfl').replace('shortTarget_genuine t hN','shortTarget_genuine t le_rfl')+'\n\n#print axioms narrow_of_checks\n'+foot(ns);write('Finite26ScopedNarrow',s)
 s=hdr(['FiniteFastCharacter','FiniteOracle26NativeChars'],ns,'')
 s+='''/-- The portable integer recursion is the canonical checked character recursion. -/
theorem direct_agrees : NativeChars.directEndpoint = directEndpoint := by
  funext u c
  induction c generalizing u with
  | nil => rfl
  | cons k c ih =>
    rw [NativeChars.directEndpoint.eq_def u (k :: c), directEndpoint.eq_def u (k :: c)]
    simp only [ih]

#print axioms direct_agrees
'''+foot(ns);write('Finite26DirectAgrees',s)
 ns='FiniteAtlas26.NativeTargets';q=''
 s=hdr(['FiniteOracle26WeightsComplete']+[f'FiniteOracle26InputBatch{k}' for k in range(31)],ns,q)
 for j in range(31):
  rows=range(j*10,min(305,j*10+10))
  for f,t in [('sourceCheck','src'),('targetCheck','tr')]:
   s+=f'theorem slab_{t}{j} : NativeWeights.slab{j}.all {f} = true := by\n  simp only [NativeWeights.slab{j},List.all_append,'+','.join(f'{t}{i}' for i in rows)+',Bool.and_true]\n'
 for f,t in [('sourceCheck','src'),('targetCheck','tr')]:
  s+=f'\ntheorem all_{t} : (NativeWeights.quickPartitionRows 26 26).all {f} = true := by\n  rw [NativeWeights.cover]\n  simp only [List.all_append,'+','.join(f'slab_{t}{j}' for j in range(31))+',Bool.and_true]\n\n'
 s+='#print axioms all_src\n#print axioms all_tr\n'+foot(ns);write('Finite26InputChecks',s)
 ns='FiniteAtlas26.Compact';q='open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset FiniteCore'
 s=hdr(['Finite26DirectAgrees','FiniteOracle26NativeInputs','FiniteSortedCertificate','SpectralHint','FiniteSources'],ns,q)
 s+='''abbrev X := NativeWeights.X
abbrev U := NativeWeights.U
abbrev limit := NativeTargets.limit
def convert (e : NativeTargets.Entry) : FiniteCore.Entry := ⟨e.rows,e.weight,e.sym,e.alt⟩
def entries := NativeTargets.entries.map convert

theorem verified : Checked 26 X entries :=
  checked_of_sort (by decide +kernel) (by decide +kernel)

theorem converted_good (L : List NativeTargets.Entry) (v : List ℕ) (p : Bool) :
    FiniteCore.listGood 26 NativeChars.fitted U (L.map convert) v p =
    NativeTargets.listGood 26 NativeChars.fitted NativeWeights.U L v p := by
  simp only [FiniteCore.listGood,NativeTargets.listGood,List.map_map]
  rfl

theorem converted_check (L : List NativeTargets.Entry) (v : List ℕ) :
    FiniteCore.listCheck 26 NativeChars.fitted U (L.map convert) limit v =
    NativeTargets.listCheck 26 NativeChars.fitted NativeWeights.U L NativeTargets.limit v := by
  simp only [FiniteCore.listCheck,NativeTargets.listCheck,←List.map_take,converted_good]
  rfl

#print axioms verified
'''+foot(ns);write('Finite26CompactEntries',s)
 s=hdr(['Finite26ScopedNarrow','Finite26CompactEntries','Finite26InputChecks','FiniteOracle26NativeCorrect','FiniteSourceNorm','FiniteAtlas22'],ns,q)
 s+='''theorem source_rows : (finiteSource 16).rowLens = NativeTargets.source := by
  change (ofRowLens (finiteSourceRows 16) _).rowLens = NativeTargets.source
  rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 16, 0 < x)]
  rfl

private theorem fit : NativeChars.fitted = directEndpoint := NativeChars.fitted_eq.trans direct_agrees

theorem narrow : Narrow 16 4 := by
  apply narrow_of_checks directEndpoint (directEndpoint_correct 26) X U
    (entries.map Entry.cls) limit
  · apply sparse_source (canonicalTableau _ (finiteSource_card 16)) X
    · exact NativeWeights.complete_norm
    · rw [source_rows]
      have h : sourceHint X NativeTargets.source = NativeTargets.sourceCheck := by
        unfold sourceHint NativeTargets.sourceCheck
        rw [←fit]
        rfl
      rw [h]
      exact NativeTargets.all_src
  · intro p
    rw [class_energy_ordered]
    cases p
    · exact NativeWeights.complete_neg
    · exact NativeWeights.complete_pos
  · exact checked_order verified
  · rw [FiniteCore.check_eq verified,←fit]
    have h : sixOffCheck 26 4 (FiniteCore.listCheck 26 NativeChars.fitted U entries limit)
        = NativeTargets.targetCheck := by
      funext v
      unfold sixOffCheck NativeTargets.targetCheck NativeTargets.sixOffCheck
      split
      · rfl
      · exact converted_check NativeTargets.entries v
    rw [h]
    exact NativeTargets.all_tr

/-- Both true exchange sectors at every required irreducible in S₂₆, as well as all
four intrinsic exceptional/sign conclusions of the ranked optimal-split statement. -/
theorem degree_26_optimal (a : Tableau 26 (finiteSource 16)) : OptimalSplitSource a := by
  apply FiniteCore.strip_step 10 _ _ a
  · have E : FiniteCore.stripDonor 10 = 12 := by decide +kernel
    rw [E]
    exact FiniteAtlas22.degree_22_optimal _
  · have E : FiniteCore.stripGap 10 = 4 := by decide +kernel
    rw [E]
    exact narrow

#print axioms degree_26_optimal
'''+foot(ns);write('Finite26CompactOptimal',s)
if __name__=='__main__':make()
