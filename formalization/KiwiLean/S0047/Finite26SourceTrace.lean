import KiwiLean.S0047.Finite26DirectAgrees
import KiwiLean.S0047.Finite26SuffixInputs
import KiwiLean.S0047.FiniteOracle26WeightsComplete
import KiwiLean.S0047.FiniteSourceNorm
import KiwiLean.S0047.FiniteClassListEnergy
import KiwiLean.S0047.FiniteSources

namespace KiwiLean.S0047.FiniteAtlas26.SourceTrace

noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 35000
open OAI.Saxl OAI.Saxl.Columns YoungDiagram Finset

private theorem enum_aux (t n k : ℕ) : NativeWeights.rowsFuel t n k = rowsFuel t n k := by
  induction t generalizing n k with
  | zero => cases n <;> rfl
  | succ t ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases k with
      | zero => rfl
      | succ k => simp only [NativeWeights.rowsFuel, rowsFuel, ih]

theorem rows_eq (n k : ℕ) : NativeWeights.quickPartitionRows n k = quickPartitionRows n k :=
  enum_aux _ _ _

private theorem term_eq : NativeWeights.sourceTerm 26 NativeWeights.X = sourceTerm 26 NativeWeights.X := by
  funext v
  rfl'

theorem norm : ((quickPartitionRows 26 26).map (sourceTerm 26 NativeWeights.X)).sum = (Nat.factorial 26 : ℤ) := by
  rw [←rows_eq, ←term_eq]
  exact NativeWeights.complete_norm

private theorem energy_term_eq (p : Bool) :
    NativeWeights.finiteEnergyTerm 26 NativeWeights.X p = finiteEnergyTerm 26 NativeWeights.X p := by
  funext v
  rfl'

theorem energy_checked (p : Bool) :
    energy (quickClassCatalogue 26) (classSize 26) (twiceSignedRow p NativeWeights.X) = NativeWeights.U p := by
  rw [class_energy_ordered, ←rows_eq, ←energy_term_eq]
  cases p
  · exact NativeWeights.complete_neg
  · exact NativeWeights.complete_pos

private theorem shape_eq : (finiteSource 16).rowLens = NativeSuffix.source := by
  change (ofRowLens (finiteSourceRows 16) _).rowLens = NativeSuffix.source
  rw [rowLens_ofRowLens_eq_self (by decide : ∀ x ∈ finiteSourceRows 16, 0 < x)]
  rfl

theorem predicate_eq :
    NativeSuffix.sourceFor NativeChars.directEndpoint = sourceHint NativeWeights.X (finiteSource 16).rowLens := by
  rw [Compact.direct_agrees, shape_eq]
  rfl'

theorem genuine_of_rows
    (ok : (NativeWeights.quickPartitionRows 26 26).all (NativeSuffix.sourceFor NativeChars.directEndpoint) = true)
    (a : Tableau 26 (finiteSource 16)) (g : Equiv.Perm (Fin 26)) :
    (NativeWeights.X g.cycleType : ℂ) = (spechtRep a).character g := by
  rw [rows_eq, predicate_eq] at ok
  have H := sparse_source a NativeWeights.X norm ok g.cycleType (by rw [quickClassCatalogue_eq]; exact cycleType_mem g)
  rw [H, quickFullRows_eq, fullCycleRows_perm]
  exact (directEndpoint_correct 26).genuine le_rfl a g

#print axioms norm
#print axioms energy_checked
#print axioms genuine_of_rows

end
end KiwiLean.S0047.FiniteAtlas26.SourceTrace
