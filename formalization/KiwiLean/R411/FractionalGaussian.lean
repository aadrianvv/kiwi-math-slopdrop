import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The fractional weight as a Gaussian difference integral -/

namespace KiwiLean.R411

open MeasureTheory Set Real Filter
open scoped Topology

noncomputable def gaussianDifference (y t : ℝ) := (1 - Real.exp (-y*t^2))/t^2

theorem gaussianDifference_nonneg {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    0 ≤ gaussianDifference y t := by
  apply div_nonneg _ (sq_nonneg _)
  rw [sub_nonneg, Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy) (sq_nonneg _)

/-- Integration by parts with vanishing boundary terms recovers `√(π y)`. -/
theorem gaussianDifference_integral {y : ℝ} (hy : 0 < y) :
    IntegrableOn (gaussianDifference y) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), gaussianDifference y t) = √π * √y := by
  let f := fun t : ℝ => Real.exp (-y*t^2)
  let v := fun t => (1 - f t)/t
  let P := fun t => 2*y*(∫ x in (0 : ℝ)..t, f x) - v t
  have hc : Continuous f := by unfold f; fun_prop
  have hd (t : ℝ) : HasDerivAt f (f t * (-y*(2*t))) t := by
    simpa [f] using (((hasDerivAt_id' t).pow 2).const_mul (-y)).exp
  have hi (t : ℝ) : HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, f x) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hv : ContinuousWithinAt v (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    have he := ((hd 0).const_sub 1).tendsto_slope_zero_right
    simp only [f, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.exp_zero, sub_self, zero_add,
      sub_zero, neg_zero, smul_eq_mul] at he
    simpa [ContinuousWithinAt, v, f, div_eq_inv_mul] using he
  have hp : ContinuousWithinAt P (Ici 0) 0 :=
    (continuousWithinAt_const.mul (hi 0).continuousAt.continuousWithinAt).sub hv
  have hP (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      HasDerivAt P (gaussianDifference y t) t := by
    have ht' : 0 < t := ht
    have hv' := ((hd t).const_sub 1).div (hasDerivAt_id' t) ht'.ne'
    have h := ((hi t).const_mul (2*y)).sub hv'
    convert h using 1
    unfold gaussianDifference f
    field_simp
    ring
  have hl : Tendsto P atTop (𝓝 (2*y * (√(π/y)/2) - 0)) := by
    have hf : Tendsto f atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop_of_neg (neg_neg_of_pos hy))
    have ht : Tendsto v atTop (𝓝 0) := (tendsto_const_nhds.sub hf).div_atTop tendsto_id
    have h := intervalIntegral_tendsto_integral_Ioi 0
      (integrable_exp_neg_mul_sq hy).integrableOn tendsto_id
    rw [integral_gaussian_Ioi y] at h
    exact (h.const_mul (2*y)).sub ht
  have hpos (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) := gaussianDifference_nonneg hy.le t
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hp hP hpos hl, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hp hP hpos hl, show P 0 = 0 by simp [P, v],
    sqrt_div Real.pi_pos.le]
  field_simp
  rw [sq_sqrt hy.le]
  ring

#print axioms gaussianDifference_integral

end KiwiLean.R411
