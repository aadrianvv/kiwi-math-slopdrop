import KiwiLean.P4a.MovingExtract
import KiwiLean.P4a.MovingFold

/-! Split a physical observation horizon into full log-time unit blocks
and the last partial block. Both endpoints may be tested twice but
unobserved endpoints never receive an extra constraint. -/
namespace KiwiLean.P4a.Moving
open Set MeasureTheory Filter
noncomputable section

variable {Ω S : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ → Ω → ℝ} {Z : ℝ → Ω → S} {g : S → ℝ}

theorem prefix_tail (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t) (A : Set ℝ) (B : ℝ → ℝ)
    (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    actual X (A ∩ Icc 0 (n+s)) B =ᵐ[P]
      prefixEvent Z g (fun j ↦ (unitTests A B j).q) (fun j ↦ (unitTests A B j).b) n ∩
        block Z g (extract A B n s).q (extract A B n s).b n := by
  induction n generalizing s with
  | zero =>
    rw [prefix_zero,univ_inter,Nat.cast_zero]
    exact extract_eq hc he A B 0 s
  | succ n ih =>
    have hsplit := actual_split X A B 0 (Nat.cast_nonneg (n+1)) hs
    rw [zero_add,Nat.cast_succ] at hsplit
    rw [Nat.cast_succ,hsplit,prefix_succ]
    filter_upwards [ih zero_le_one,extract_eq hc he A B ((n:ℝ)+1) s]
      with ω h₁ h₂
    simp only [mem_inter_iff] at h₁ ⊢
    exact congrArg₂ And h₁ h₂

theorem prefix_full (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (he : ∀ t, X t =ᵐ[P] g ∘ Z t) (A : Set ℝ) (B : ℝ → ℝ)
    {n : ℕ} (hn : 0 < n) :
    actual X (A ∩ Icc 0 n) B =ᵐ[P]
      prefixEvent Z g (fun j ↦ (unitTests A B j).q) (fun j ↦ (unitTests A B j).b) n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.cast_succ,prefix_succ]
  exact prefix_tail hc he A B j zero_le_one

#print axioms prefix_tail
#print axioms prefix_full
end
end KiwiLean.P4a.Moving
