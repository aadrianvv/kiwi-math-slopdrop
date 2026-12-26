import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace KiwiLean.S0003
noncomputable section

/-- Uniform second-order remainder for the polynomial on the whole closed
unit interval, without a differentiability or Taylor assumption. -/
theorem finite_binomial_upper (β : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      (1+s)^β ≤ 1+(β:ℝ)*s+C*s^2 := by
  induction β with
  | zero =>
    exact ⟨0, le_rfl, fun s _ _ => by simp⟩
  | succ β ih =>
    obtain ⟨C,hC,H⟩ := ih
    refine ⟨(β:ℝ)+2*C,by positivity,?_⟩
    intro s hlo hhi
    rw [pow_succ,Nat.cast_succ]
    have hn : 0 ≤ 1+s := by linarith
    have hmul := mul_le_mul_of_nonneg_right (H s hlo hhi) hn
    have hsq : 0 ≤ C*s^2 := by positivity
    have hcubic := mul_le_mul_of_nonneg_left hhi hsq
    nlinarith only [hmul,hcubic]

/-- A single uniform quadratic error constant for the soft support radius,
including the genuine angular derivative contribution. The radius is
1+δ(h_t−ζ), and the smoothing error is at most δL. -/
theorem soft_radius_binomial_upper (β : ℕ) (M L B : ℝ)
    (_hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ δ h ht ζ : ℝ, 0 ≤ δ → δ ≤ 1 → |h-ζ| ≤ M →
        h ≤ ht → ht-h ≤ δ*L →
        1/2 ≤ 1+δ*(ht-ζ) → 1+δ*(ht-ζ) ≤ 2 →
        (1+δ*(ht-ζ))^β + (1+δ*(ht-ζ))^(β-2)*(δ*B)^2 ≤
          1+(β:ℝ)*δ*(h-ζ)+K*δ^2 := by
  obtain ⟨C,hC,H⟩ := finite_binomial_upper β
  refine ⟨C*(M+L)^2+(β:ℝ)*L+2^(β-2)*B^2,by positivity,?_⟩
  intro δ h ht ζ hd hd1 hm hht hdiff hrlo hrhi
  have hn : 0 ≤ 1+δ*(ht-ζ) := by linarith
  have hs : -1 ≤ δ*(ht-ζ) := by linarith
  have hs' : δ*(ht-ζ) ≤ 1 := by linarith
  have HB := H (δ*(ht-ζ)) hs hs'
  have hdl : δ*L ≤ L := by nlinarith only [mul_le_mul_of_nonneg_right hd1 hL]
  have hDiffAbs : |ht-h| ≤ L := by rw [abs_of_nonneg (sub_nonneg.mpr hht)]; linarith
  have hT : |ht-ζ| ≤ M+L := by
    calc
      |ht-ζ| = |(h-ζ)+(ht-h)| := by congr 1; ring
      _ ≤ |h-ζ|+|ht-h| := abs_add_le _ _
      _ ≤ M+L := add_le_add hm hDiffAbs
  have hT2 : (ht-ζ)^2 ≤ (M+L)^2 := by
    rw [← sq_abs (ht-ζ)]
    exact pow_le_pow_left₀ (abs_nonneg _) hT _
  have hq := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ C*δ^2 by positivity)
  have he := mul_le_mul_of_nonneg_left hdiff (show 0 ≤ (β:ℝ)*δ by positivity)
  have hp : (1+δ*(ht-ζ))^(β-2) ≤ (2:ℝ)^(β-2) :=
    pow_le_pow_left₀ hn hrhi _
  have ha := mul_le_mul_of_nonneg_right hp (sq_nonneg (δ*B))
  nlinarith only [HB,hq,he,ha]

#print axioms finite_binomial_upper
#print axioms soft_radius_binomial_upper
end
end KiwiLean.S0003
