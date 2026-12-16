import KiwiLean.R199.RealDichotomy
import KiwiLean.R199.RealInput

/-!
# Transferring the real-sign bounds to distinct subset products

The only inputs are uniform statements about real signs. In
particular stability uses the same sign both for the numerical
gain and for comparison of the original set with the extremizer.
-/

namespace KiwiLean.R199

open Finset Filter
open scoped symmDiff
noncomputable section

private theorem symm_bound (A E : Finset ℕ) :
    ((A ∆ E).card:ℝ) ≤ 2*((A \ E).card:ℝ) + E.card - A.card := by
  have a : ((A \ E).card:ℝ) + (A ∩ E).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A E
  have e : ((E \ A).card:ℝ) + (E ∩ A).card = E.card := by
    exact_mod_cast card_sdiff_add_card_inter E A
  rw [inter_comm] at e
  rw [Finset.symmDiff_def]
  apply le_trans (union_bound Subset.rfl)
  linarith

namespace RealInput

theorem near_sign (input : RealInput) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ A ⊆ segment N, EqualParity A → (alpha-μ)*N ≤ A.card →
        ∃ h : Sign, A.card + ((A \ h.negative N).card:ℝ)/8 ≤
          (h.negative N).card + ε*N := by
  obtain ⟨κ, kp, split⟩ := real_dichotomy
  let μ := min (κ/2) (alpha-33/40)
  have mp : 0 < μ := lt_min (by positivity) (sub_pos.mpr alpha_gt)
  refine ⟨μ, mp, ?_⟩
  intro ε ep
  filter_upwards [split ε ep, input.large_mean (κ/2) (by positivity)] with N dich lim
  intro A sub par large
  have h₁ := mul_le_mul_of_nonneg_right (show μ ≤ κ/2 from min_le_left _ _) (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right
    (show μ ≤ alpha-33/40 from min_le_right _ _) (Nat.cast_nonneg N)
  rcases dich A sub par (by linarith) with ⟨h, mass, plus⟩|done
  · exact (mass.not_gt (lim h (by linarith))).elim
  · exact done

theorem upper_parity (input : RealInput) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ A ⊆ segment N, EqualParity A → (A.card:ℝ) ≤ (alpha+ε)*N := by
  obtain ⟨μ, mp, near⟩ := input.near_sign
  have half : 0 < ε/2 := by positivity
  filter_upwards [near (ε/2) half, input.upper (ε/2) half] with N sign upper
  intro A sub par
  by_cases large : (alpha-μ)*N ≤ A.card
  · obtain ⟨h, eq⟩ := sign A sub par large
    linarith [upper h, Nat.cast_nonneg (α := ℝ) (A \ h.negative N).card]
  · exact (le_of_not_ge large).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg N))

theorem stable_parity (input : RealInput) {ε : ℝ} (pos : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, ∀ A ⊆ segment N, EqualParity A →
      (alpha-δ)*N ≤ A.card → ((A ∆ extremizer N).card:ℝ) ≤ ε*N := by
  obtain ⟨μ, mp, near⟩ := input.near_sign
  obtain ⟨σ, sp, stable⟩ := input.stability (ε/8) (by positivity)
  let δ := min μ (min (σ/2) (ε/100))
  have dp : 0 < δ := by unfold δ; positivity
  refine ⟨δ, dp, ?_⟩
  filter_upwards [near δ dp, input.upper δ dp, stable] with N sign upper final
  intro A sub par large
  have h₁ := mul_le_mul_of_nonneg_right (show δ ≤ μ from min_le_left _ _) (Nat.cast_nonneg N)
  have h₂ := mul_le_mul_of_nonneg_right
    (show δ ≤ σ/2 from (min_le_right _ _).trans (min_le_left _ _)) (Nat.cast_nonneg N)
  have h₃ := mul_le_mul_of_nonneg_right
    (show δ ≤ ε/100 from (min_le_right _ _).trans (min_le_right _ _)) (Nat.cast_nonneg N)
  obtain ⟨h, gain⟩ := sign A sub par (by linarith)
  have close := final h (by
    linarith [Nat.cast_nonneg (α := ℝ) (A \ h.negative N).card])
  have size := upper (hallSign N)
  rw [hallSign_negative] at size
  apply le_trans (symm_bound A (extremizer N))
  linarith [diff_triangle A (h.negative N) (extremizer N), upper h,
    mul_nonneg pos.le (Nat.cast_nonneg N)]

end RealInput
end
end KiwiLean.R199
