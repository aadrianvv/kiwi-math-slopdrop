
import KiwiLean.R192.PositiveStableLaw
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv


/-! # The first tilted moment of the actual scalar positive stable law -/

namespace KiwiLean.R192.StableTiltedFirstMoment

open Filter MeasureTheory Set PositiveStableLaw
open scoped Topology
noncomputable section

theorem dominated_laplace_derivative (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => -x * Real.exp (-(t * x))) μ ∧
    HasDerivAt (fun s : ℝ => ∫ x, Real.exp (-(s * x)) ∂μ)
      (∫ x, -x * Real.exp (-(t * x)) ∂μ) t := by
  let F : ℝ → ℝ → ℝ := fun s x => Real.exp (-(s * x))
  let D : ℝ → ℝ → ℝ := fun s x => -x * Real.exp (-(s * x))
  let c : ℝ := t / 2
  have hc : 0 < c := half_pos ht
  have hct : c < t := half_lt_self ht
  have Fm (s : ℝ) : AEStronglyMeasurable (F s) μ := by
    unfold F
    fun_prop
  have Di : AEStronglyMeasurable (D t) μ := by
    unfold D
    fun_prop
  have Fi : Integrable (F t) μ := by
    apply (integrable_const (1 : ℝ)).mono' (Fm t)
    filter_upwards [hμ] with x hx
    change ‖Real.exp (-(t * x))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg ht.le hx))
  have Db : ∀ᵐ x ∂μ, ∀ s ∈ Ioi c, ‖D s x‖ ≤ c⁻¹ := by
    filter_upwards [hμ] with x hx s hs
    have hcs : c ≤ s := (show c < s from hs).le
    have he : Real.exp (-(s * x)) ≤ Real.exp (-(c * x)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hcs hx))
    have hbe : c * x * Real.exp (-(c * x)) ≤ 1 := by
      refine (Real.mul_exp_neg_le_exp_neg_one _).trans ?_
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by norm_num)
    change ‖-x * Real.exp (-(s * x))‖ ≤ c⁻¹
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hx, abs_of_pos (Real.exp_pos _),
      inv_eq_one_div, le_div_iff₀ hc]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hx) hc.le
    calc
      _ ≤ x * Real.exp (-(c * x)) * c := hh
      _ = c * x * Real.exp (-(c * x)) := by ring
      _ ≤ 1 := hbe
  have Dd : ∀ᵐ x ∂μ, ∀ s ∈ Ioi c, HasDerivAt (F · x) (D s x) s := by
    apply Eventually.of_forall
    intro x s _
    unfold F D
    have he := ((hasDerivAt_id s).mul_const x).neg.exp
    simpa [mul_comm] using he
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioi_mem_nhds hct)
    (Eventually.of_forall Fm) Fi Di Db (integrable_const _) Dd

theorem stable_tilted_first_moment {α t : ℝ} (hα : 0 < α) (hα₁ : α < 1) (ht : 0 < t) :
    (∫ x, x * Real.exp (-(t * x)) ∂stableLaw α) =
      α * t ^ (α - 1) * Real.exp (-(t ^ α)) := by
  have hμ := (stableLaw_positive hα hα₁).mono (fun _ hx => hx.le)
  have hd := (dominated_laplace_derivative (stableLaw α) hμ ht).2
  have ha := (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).neg.exp
  have he : (fun s : ℝ => ∫ x, Real.exp (-(s * x)) ∂stableLaw α) =ᶠ[𝓝 t]
      (fun s : ℝ => Real.exp (-(s ^ α))) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact stableLaw_laplace hα hα₁ (show 0 < s from hs).le
  have hi := hd.unique (ha.congr_of_eventuallyEq he)
  simp only [neg_mul, integral_neg, Pi.neg_apply, mul_neg] at hi
  rw [neg_inj] at hi
  simpa [mul_comm] using hi

end
end KiwiLean.R192.StableTiltedFirstMoment
