import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The uniform cubic Taylor remainder for the centered Fourier factors -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Complex
open scoped BigOperators

namespace KiwiLean.R404

theorem norm_imaginary_exp_quadratic_remainder (t : ℝ) :
    ‖Complex.exp ((t:ℂ)*I) - (1+(t:ℂ)*I+( (t:ℂ)*I)^2/2)‖ ≤
      (4+Real.exp 1)*|t|^3 := by
  let z : ℂ := (t:ℂ)*I
  have hz : ‖z‖ = |t| := by
    dsimp [z]
    rw [Complex.norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have hE : ‖Complex.exp z‖ = 1 := by
    dsimp [z]
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  change ‖Complex.exp z - (1+z+z^2/2)‖ ≤ (4+Real.exp 1)*|t|^3
  by_cases h : |t| ≤ 1
  · have H := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    have Hs : (∑ k ∈ Finset.range 3, z^k/(k.factorial:ℂ)) = 1+z+z^2/2 := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [Hs,hz] at H
    exact H.trans (by
      rw [mul_comm (4+Real.exp 1)]
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h).trans (by linarith))
        (pow_nonneg (abs_nonneg _) _))
  · have hb : 1 ≤ |t| := le_of_lt (lt_of_not_ge h)
    have h1 : 1 ≤ |t|^3 := one_le_pow₀ hb
    have h2 : |t| ≤ |t|^3 := by simpa only [pow_one] using
      (pow_le_pow_right₀ hb (by decide : (1:ℕ)≤3))
    have h3 : |t|^2 ≤ |t|^3 := pow_le_pow_right₀ hb (by decide)
    have q : ‖(1+z+z^2/2 : ℂ)‖ ≤ 1+|t|+|t|^2/2 := by
      refine (norm_add_le ..).trans ?_
      apply add_le_add
      · simpa only [norm_one,hz] using (norm_add_le (1:ℂ) z)
      · rw [Complex.norm_div,Complex.norm_pow,hz]
        norm_num
    have H := (norm_sub_le (Complex.exp z) (1+z+z^2/2)).trans (add_le_add_right q _)
    rw [hE] at H
    have H₄ : 1+(1+|t|+|t|^2/2) ≤ 4*|t|^3 := by linarith
    exact H.trans (H₄.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (Real.exp_nonneg _)) (pow_nonneg (abs_nonneg _) _)))

/-- The factor remainder is controlled by the absolute third centered moment,
without a bounded-support premise on the reservoir variable. -/
theorem centeredCharacteristic_second_order {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (u : ℝ)
    (hx : Measurable X) (h1 : Integrable X μ)
    (h2 : Integrable (fun ω => X ω^2) μ) (h3 : Integrable (fun ω => |X ω|^3) μ)
    (hCenter : (∫ ω, X ω ∂μ) = 0) :
    ‖(∫ ω, Complex.exp (((u*X ω:ℝ):ℂ)*I) ∂μ) -
      ((1-u^2/2*(∫ ω, X ω^2 ∂μ):ℝ):ℂ)‖ ≤
      (4+Real.exp 1)*|u|^3*(∫ ω, |X ω|^3 ∂μ) := by
  let A : ℂ := (u:ℂ)*I
  let B : ℂ := ((-(u^2/2):ℝ):ℂ)
  let F (ω : Ω) : ℂ := Complex.exp (((u*X ω:ℝ):ℂ)*I)
  let G (ω : Ω) : ℂ := 1 + A*(X ω:ℂ) + B*((X ω^2:ℝ):ℂ)
  have hF : Integrable F μ := by
    have hm : Measurable F := Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hx)).mul measurable_const)
    exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable (ae_of_all _ (fun ω => by
      dsimp [F]
      rw [Complex.norm_exp]
      simp [Complex.mul_re]))
  have hG1 := (Integrable.ofReal (μ := μ) h1).const_mul A
  have hG2 := (Integrable.ofReal (μ := μ) h2).const_mul B
  have hG : Integrable G μ := ((integrable_const (1:ℂ)).add hG1).add hG2
  have eqG : (∫ ω, G ω ∂μ) = ((1-u^2/2*(∫ ω, X ω^2 ∂μ):ℝ):ℂ) := by
    have H₁ : (∫ ω, (1:ℂ)+A*(X ω:ℂ) ∂μ) =
        (∫ _ω, (1:ℂ) ∂μ)+(∫ ω, A*(X ω:ℂ) ∂μ) :=
      integral_add (integrable_const _) hG1
    calc
      _ = (∫ ω, (1:ℂ)+A*(X ω:ℂ) ∂μ)+(∫ ω, B*((X ω^2:ℝ):ℂ) ∂μ) :=
        integral_add ((integrable_const _).add hG1) hG2
      _ = _ := by
        rw [H₁, integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul,
          integral_complex_ofReal,integral_complex_ofReal,hCenter]
        dsimp [A,B]
        push_cast
        ring
  change ‖(∫ ω, F ω ∂μ)-_‖ ≤ _
  rw [← eqG,← integral_sub hF hG]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := h3.const_mul ((4+Real.exp 1)*|u|^3)
  have H := integral_mono (hF.sub hG).norm hi (fun ω => ?_)
  · rwa [integral_const_mul] at H
  · have H := norm_imaginary_exp_quadratic_remainder (u*X ω)
    have hQ : G ω = 1+((u*X ω:ℝ):ℂ)*I+((((u*X ω:ℝ):ℂ)*I)^2)/2 := by
      dsimp [G,A,B]
      push_cast
      rw [mul_pow,Complex.I_sq]
      ring
    change ‖F ω-G ω‖ ≤ _
    rw [hQ]
    dsimp [F]
    simp only [abs_mul,mul_pow,mul_assoc] at H ⊢
    exact H

#print axioms norm_imaginary_exp_quadratic_remainder
#print axioms centeredCharacteristic_second_order

end KiwiLean.R404
