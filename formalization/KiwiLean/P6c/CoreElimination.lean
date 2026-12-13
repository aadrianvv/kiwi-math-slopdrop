import KiwiLean.P6c.CoreScale
import KiwiLean.P6c.StructureMaximal

/-! A sparse affine maximizer has no internal comparison or mixed
orientation on its extracted core. -/
namespace KiwiLean.P6c.Structure
open Finset
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [PartialOrder V]
variable {C : Finset V} {r q K B : ℕ}

theorem Core.no_defect (H : Core r q K C) (hB : 0 < B)
    (hs : Fintype.card V ≤ 4*B*q) (hn : coreOnset r B K ≤ Fintype.card V)
    (hm : comparisonCount V ≤ r*(Fintype.card V-r)) (hmax : MaximalAtCount V) :
    ¬coreDefect C := by
  intro hbad
  obtain ⟨u,_,_,hcmp,hbeat⟩ := H.defect_beaten hB hs hn hm hbad
  have hr : r ≤ Fintype.card V := H.size_eq ▸ Finset.card_le_univ C
  have hv : Fintype.card (Fin (Fintype.card V-r) ⊕ ↥C) = Fintype.card V := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, H.size_eq]
    exact Nat.sub_add_cancel hr
  have hle := @hmax (Fin (Fintype.card V-r) ⊕ ↥C) _ _
    (layerOrder (canonicalNeighbors (Fintype.card V-r) u)) hv hcmp
  exact hbeat.not_ge hle

/-- Uniform in the order and ground type. The count cap is tested on the
particular population; the theorem does not require the slope to be integral. -/
theorem affine_clean_core (r : ℕ) (a b : ℚ) (hr : 0 < r)
    (hlo : (r:ℚ)-1 < a) (hhi : a ≤ (r:ℚ)) :
    ∃ B K n₀ : ℕ, 0 < B ∧ 0 < K ∧
      ∀ (W : Type) [Fintype W] [DecidableEq W] [PartialOrder W],
        n₀ ≤ Fintype.card W →
        (comparisonCount W:ℚ) = a*Fintype.card W+b → MaximalAtCount W →
        comparisonCount W ≤ r*(Fintype.card W-r) →
        ∃ (q : ℕ) (C : Finset W), 0 < q ∧ Fintype.card W ≤ 4*B*q ∧
          Core r q K C ∧ ¬coreDefect C := by
  obtain ⟨B,K,M,hB,hK,hex⟩ := affine_maximal r a b hr hlo hhi
  refine ⟨B,K,max M (coreOnset r B K),hB,hK,?_⟩
  intro W _ _ _ hn hm hmax hcap
  obtain ⟨hmn,hon⟩ := max_le_iff.mp hn
  obtain ⟨q,C,hq,hs,H⟩ := hex W hmn hm hmax
  exact ⟨q,C,hq,hs,H,H.no_defect hB hs hon hcap hmax⟩

#print axioms Core.no_defect
#print axioms affine_clean_core
end
end KiwiLean.P6c.Structure
