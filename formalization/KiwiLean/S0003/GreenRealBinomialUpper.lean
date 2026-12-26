import KiwiLean.S0003.GreenBinomialUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace KiwiLean.S0003
noncomputable section

/-- Handles the dimension-three inverse radius, which is not the truncated
integer exponent. The factor four is harmless at quadratic order. -/
theorem radius_real_power_le (β : ℕ) {r : ℝ} (hr : 1/2 ≤ r) (_hr' : r ≤ 2) :
    r ^ ((β:ℝ)-2) ≤ 4 * r^(β-2) := by
  have hp : 0 < r := by linarith
  rcases β with _ | β
  · norm_num only [Nat.cast_zero,zero_sub,Nat.zero_sub,pow_zero,mul_one]
    rw [Real.rpow_neg (le_of_lt hp),Real.rpow_two]
    have hs : 0 < r^2 := by positivity
    rw [inv_le_iff_one_le_mul₀ hs]
    nlinarith only [sq_nonneg (r-1/2),hr]
  rcases β with _ | β
  · norm_num only [Nat.cast_one,show (1:ℝ)-2 = -1 by norm_num,show 1-2 = (0:ℕ) by decide,pow_zero,mul_one]
    rw [Real.rpow_neg_one,inv_le_iff_one_le_mul₀ hp]
    linarith
  · have H : ((β+1+1:ℕ):ℝ)-2 = (β:ℝ) := by simp only [Nat.cast_add,Nat.cast_one]; ring
    rw [H,Real.rpow_natCast]
    have he : β+1+1-2 = β := by omega
    rw [he]
    nlinarith only [show 0 ≤ r^β by positivity]

theorem soft_radius_real_binomial_upper (β : ℕ) (M L B : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ δ h ht ζ : ℝ, 0 ≤ δ → δ ≤ 1 → |h-ζ| ≤ M →
        h ≤ ht → ht-h ≤ δ*L →
        1/2 ≤ 1+δ*(ht-ζ) → 1+δ*(ht-ζ) ≤ 2 →
        (1+δ*(ht-ζ))^β + (1+δ*(ht-ζ))^((β:ℝ)-2)*(δ*B)^2 ≤
          1+(β:ℝ)*δ*(h-ζ)+K*δ^2 := by
  obtain ⟨K,hK,H⟩ := soft_radius_binomial_upper β M L (2*B) hM hL
  refine ⟨K,hK,?_⟩
  intro δ h ht ζ hd hd1 hm hht hdiff hrlo hrhi
  have Hmain := H δ h ht ζ hd hd1 hm hht hdiff hrlo hrhi
  have p := mul_le_mul_of_nonneg_right (radius_real_power_le β hrlo hrhi) (sq_nonneg (δ*B))
  nlinarith only [Hmain,p]

#print axioms radius_real_power_le
#print axioms soft_radius_real_binomial_upper
end
end KiwiLean.S0003
