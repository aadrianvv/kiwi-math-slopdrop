import KiwiLean.S0047.MurnaghanRows
import KiwiLean.S0047.HookRows
import KiwiLean.S0047.PaddedMN
import TauCeti.RepresentationTheory.Symmetric.Specht.HookLength

namespace KiwiLean.S0047
open YoungDiagram TauCeti
noncomputable section

theorem hookRowDimension_genuine (u : List ℕ) (hu : validRows u u.sum u.sum) :
    hookRowDimension u = mnRows u (List.replicate u.sum 1) := by
  let p : Nat.Partition u.sum := ⟨u,fun {a} h => (hu.2.2 a h).1,by simp⟩
  let q := (partitionEquivConjClasses u.sum).symm (ConjClasses.mk 1)
  have hrow : (ofPartition p).rowLens = u := by
    rw [rowLens_ofPartition_eq_sort_parts]
    exact List.mergeSort_eq_self (· ≥ ·) hu.2.1.pairwise
  have hc : q.parts = ((List.replicate u.sum 1 : List ℕ) : Multiset ℕ) := by
    rw [show q.parts = (1 : Equiv.Perm (Fin u.sum)).partition.parts from
      parts_partitionEquivConjClasses_symm_mk u.sum 1]
    simp [Equiv.Perm.parts_partition,Multiset.coe_replicate]
  have e := mnRows_eq_spechtCharValue_of_parts (List.replicate u.sum 1) p q hc
  have hq : ConjClasses.mk (1 : Equiv.Perm (Fin u.sum)) = (partitionEquivConjClasses u.sum) q :=
    ((partitionEquivConjClasses u.sum).apply_symm_apply (ConjClasses.mk 1)).symm
  rw [hrow, spechtCharValue_eq_spechtChar p q hq,
    spechtChar_one, finrank_spechtModule_eq_factorial_div_prod_hookLength] at e
  calc
    hookRowDimension u = ((u.sum.factorial / ∏ c ∈ (ofPartition p).cells, (ofPartition p).hookLength c : ℕ) : ℤ) := by
      simpa only [hrow,card_ofPartition] using hookRowDimension_eq (ofPartition p)
    _ = _ := e.symm

theorem reduced_mn_genuine (u c : List ℕ) (hu : validRows u u.sum u.sum) (hc : c.sum ≤ u.sum) :
    mnWithIdentity hookRowDimension u c = mnRows u (padCycles u.sum c) :=
  mnWithIdentity_sound hookRowDimension hookRowDimension_genuine _ _ hu hc
#print axioms reduced_mn_genuine
end
end KiwiLean.S0047
