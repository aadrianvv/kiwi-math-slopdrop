import KiwiLean.R399.MajorityCharge
import KiwiLean.R399.AttachmentStep

/-! R399 §6: refining a binary block prediction changes the
fine-part discrepancy budget by at most the charged set of targets. -/

open Finset
open scoped Classical

namespace KiwiLean.R399

variable {V F Q : Type*} [DecidableEq F]

noncomputable def hitDiscrepancy (row : V → V → Bool) (fine : V → F)
    (T : Finset F) (prediction : V → Bool) (x : V) : Finset F :=
  T.filter fun f => ∃ y, fine y = f ∧ row x y ≠ prediction y

theorem discrepancy_after_adjustment (row : V → V → Bool) (fine : V → F)
    (T U : Finset F) (before after : V → Bool) (x : V) (M : ℕ)
    (budget : (hitDiscrepancy row fine T before x).card ≤ M)
    (cost : U.card ≤ 2*M)
    (adjusted : ∀ y, fine y ∈ T → before y ≠ after y → fine y ∈ U) :
    (hitDiscrepancy row fine T after x).card ≤ 3*M := by
  classical
  have inc : hitDiscrepancy row fine T after x ⊆ hitDiscrepancy row fine T before x ∪ U := by
    intro f hf
    obtain ⟨hT,y,hy,hs⟩ := mem_filter.mp hf
    by_cases h : before y = after y
    · exact mem_union_left _ (mem_filter.mpr ⟨hT,y,hy,h.symm ▸ hs⟩)
    · exact mem_union_right _ (hy ▸ adjusted y (hy.symm ▸ hT) h)
  calc
    _ ≤ (hitDiscrepancy row fine T before x ∪ U).card := card_le_card inc
    _ ≤ (hitDiscrepancy row fine T before x).card + U.card := card_union_le _ _
    _ ≤ 3*M := by omega

theorem row_disagreement_as_flip [DecidableEq V] (row : V → V → Bool) (fine : V → F)
    (T : Finset F) (p : V → Bool) (x : V) (neighbors : Finset V)
    (hN : ∀ y ∈ neighbors, row x y ≠ p y) (inside : ∀ y ∈ neighbors, fine y ∈ T)
    :
    neighbors.image fine ⊆ hitDiscrepancy row fine T p x := by
  intro f hf
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hf
  exact mem_filter.mpr ⟨inside y hy,y,rfl,hN y hy⟩

#print axioms discrepancy_after_adjustment
#print axioms row_disagreement_as_flip

end KiwiLean.R399
