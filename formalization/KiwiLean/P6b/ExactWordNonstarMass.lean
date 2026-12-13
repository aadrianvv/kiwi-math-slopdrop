import KiwiLean.P6b.ExactWordFibers
import KiwiLean.P6b.ExactPairBudget

/-! A realized nonstar word costs four inverse-size factors even if its
remaining touched positions carry arbitrary omitted-edge endpoints. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

variable {I α U : Type*} [Fintype I] [Fintype α] [DecidableEq α]
  [Finite U] {m : I → ℕ} {w : ℕ}

theorem nonstar_one_word (D : Finset (α × α)) (F : U → labels (w := w) D)
    (σ : U ↪ (∀ i, Equiv.Perm (Fin (m i))))
    (S : ∀ i, Finset (Fin (m i))) {b : ℝ} (hb : 0 < b)
    (hm : ∀ i, b ≤ (m i - (S i).card + 1 : ℕ))
    (hcount : ∑ i, (S i).card = w+4)
    (hs : ∀ {u u' : U}, F u = F u' → ∀ i, ∀ j ∈ S i, σ u i j = σ u' i j) :
    (Nat.card U : ℝ)/(∏ i, (m i).factorial : ℕ) ≤
      ((orderedPairs D).card:ℝ)*(2*(D.card:ℝ))^w*(b⁻¹)^(w+4) := by
  classical
  let _ : Fintype (labels (w := w) D) := by unfold labels; infer_instance
  have hc := ExactWordAssignment.normalized_fibers_bound F σ S hb hm hs
  rw [hcount] at hc
  have hh : (Fintype.card (labels (w := w) D):ℝ) ≤
      ((orderedPairs D).card:ℝ)*(2*(D.card:ℝ))^w := by
    exact_mod_cast (show Fintype.card (labels (w := w) D) ≤ _ from
      (Nat.card_eq_fintype_card (α := labels (w := w) D)) ▸ nonstar_label_count D)
  exact hc.trans (mul_le_mul_of_nonneg_right hh (by positivity))

#print axioms nonstar_one_word

end
end KiwiLean.P6b.Exact
