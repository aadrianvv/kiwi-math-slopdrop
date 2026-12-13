import KiwiLean.P6c.SectorSum
import Mathlib.Data.Fin.Rev

/-! Switch a leaf-indexed incidence family to center-indexed neighborhoods.
This reverses every edge, so rank reversal is required as well as a swap. -/
namespace KiwiLean.P6c
open Finset
noncomputable section

variable {A B : Type} [Fintype B] [DecidableEq A]

def transposeLayer (N : B → Finset A) (a : A) : Finset B :=
  univ.filter (fun b ↦ a ∈ N b)

@[simp] theorem mem_transposeLayer (N : B → Finset A) (a : A) (b : B) :
    b ∈ transposeLayer N a ↔ a ∈ N b := by
  simp [transposeLayer]

theorem transposeLayer_card (N : B → Finset A) (a : A) :
    (transposeLayer N a).card = layerDegree N a := by
  rw [transposeLayer,Finset.card_eq_sum_ones,Finset.sum_filter,layerDegree]

variable [Fintype A] [DecidableEq B]

@[simp] theorem transposeLayer_twice (N : B → Finset A) :
    transposeLayer (transposeLayer N) = N := by
  funext b
  ext a
  simp only [mem_transposeLayer]

theorem layerExtensionCount_of_transpose (N : B → Finset A) (M : A → Finset B)
    (hM : ∀ a b, b ∈ M a ↔ a ∈ N b) :
    layerExtensionCount M = layerExtensionCount N := by
  let d : (B ⊕ A) ≃ (A ⊕ B) := Equiv.sumComm B A
  let c : Fin (Fintype.card (B ⊕ A)) ≃ Fin (Fintype.card (A ⊕ B)) :=
    finCongr (Fintype.card_congr d)
  let J : RankOrder (B ⊕ A) ≃ RankOrder (A ⊕ B) :=
    Equiv.equivCongr d (c.trans Fin.revPerm)
  have he (r : RankOrder (B ⊕ A)) :
      (∀ b a, a ∈ N b → r (.inr a) ≤ r (.inl b)) ↔
      (∀ a b, b ∈ M a → (J r) (.inr b) ≤ (J r) (.inl a)) := by
    constructor
    · intro hr a b hb
      change Fin.rev (c (r (.inl b))) ≤ Fin.rev (c (r (.inr a)))
      apply Fin.rev_le_rev.mpr
      exact hr b a ((hM a b).mp hb)
    · intro hr b a ha
      have h := hr a b ((hM a b).mpr ha)
      change Fin.rev (c (r (.inl b))) ≤ Fin.rev (c (r (.inr a))) at h
      have h' := Fin.rev_le_rev.mp h
      exact h'
  let E : incidentRanks N ≃ incidentRanks M := J.subtypeEquiv he
  rw [← incidentRanks_eq_layerExtensionCount M,← incidentRanks_eq_layerExtensionCount N]
  exact (Nat.card_congr E).symm

theorem layerExtensionCount_transpose (N : B → Finset A) :
    layerExtensionCount (transposeLayer N) = layerExtensionCount N :=
  layerExtensionCount_of_transpose N (transposeLayer N) (mem_transposeLayer N)

#print axioms layerExtensionCount_transpose
end
end KiwiLean.P6c
