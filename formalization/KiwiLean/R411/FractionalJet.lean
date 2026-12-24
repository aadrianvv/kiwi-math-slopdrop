import KiwiLean.R411.FractionalBound
import KiwiLean.R411.FractionalGaussian

/-! # The fractional-weight jet of Karlin's half-line test

The Gaussian difference identity and Fubini give the integral of a
difference of Laplace jets. The absolute integrability needed here follows
from the ordinary first moment of a signed mode.
-/

namespace KiwiLean.R411

open MeasureTheory Set Real Filter
open scoped Topology

noncomputable def fractionalWeight (z y : ℝ) := 2 * √(y/π) * Real.exp (-z*y)

private theorem exp_weight_bound {z y : ℝ} (hz : 0 < z) (hy : 0 < y) :
    ‖Real.exp (-z*y)‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz.le) hy.le

private theorem exp_weight_integrable {h : ℝ → ℝ} (hc : Continuous h)
    (hi : IntegrableOn h (Ioi 0)) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun y => Real.exp (-z*y) * h y) (Ioi 0) := by
  refine hi.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (exp_weight_bound hz hy)

private theorem difference_integrable {h : ℝ → ℝ} (hc : Continuous h)
    (hi : IntegrableOn h (Ioi 0)) (hm : IntegrableOn (fun y => y * h y) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    Integrable (fun p : ℝ × ℝ =>
      gaussianDifference p.2 p.1 * (Real.exp (-z*p.2) * h p.2))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  apply (integrable_prod_iff' (Measurable.aestronglyMeasurable
    (by unfold gaussianDifference; fun_prop))).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact (gaussianDifference_integral hy).1.mul_const _
  have aux : IntegrableOn (fun y => √π * √y * ‖Real.exp (-z*y) * h y‖) (Ioi 0) := by
    refine ((hi.norm.add hm.norm).const_mul (√π)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    have hs : √y ≤ 1+y := by nlinarith [Real.sq_sqrt hy'.le, sq_nonneg (√y - 1)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    change _ ≤ ‖h y‖ + ‖y * h y‖
    rw [norm_mul y, Real.norm_eq_abs y, abs_of_pos hy', ← one_add_mul]
    exact mul_le_mul hs
      (mul_le_of_le_one_left (norm_nonneg _) (exp_weight_bound hz hy'))
      (by positivity) (by positivity)
  apply aux.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have he (t : ℝ) : ‖gaussianDifference y t * (Real.exp (-z*y) * h y)‖ =
      gaussianDifference y t * ‖Real.exp (-z*y) * h y‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (gaussianDifference_nonneg (le_of_lt hy) t)]
  simp_rw [he, integral_mul_const, (gaussianDifference_integral hy).2]

theorem fractional_identity {h : ℝ → ℝ} (hc : Continuous h)
    (hi : IntegrableOn h (Ioi 0)) (hm : IntegrableOn (fun y => y * h y) (Ioi 0))
    {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fun t => (halfLaplace h z - halfLaplace h (z+t^2))/t^2) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), fractionalWeight z y * h y) =
      (2/π) * ∫ t in Ioi (0 : ℝ), (halfLaplace h z - halfLaplace h (z+t^2))/t^2 := by
  let F := fun t y => gaussianDifference y t * (Real.exp (-z*y) * h y)
  have hiF : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
    difference_integrable hc hi hm hz
  have he (t : ℝ) : (halfLaplace h z - halfLaplace h (z+t^2))/t^2 =
      ∫ y in Ioi (0 : ℝ), F t y := by
    unfold halfLaplace
    rw [← integral_sub (exp_weight_integrable hc hi hz)
      (exp_weight_integrable hc hi (by positivity)), ← integral_div]
    apply integral_congr_ae
    filter_upwards with y
    unfold F gaussianDifference
    rw [show -(z+t^2)*y = -y*t^2 + -z*y by ring, Real.exp_add]
    ring
  simp_rw [he]
  refine ⟨hiF.integral_prod_left, ?_⟩
  rw [integral_integral_swap (f := F) hiF, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  unfold F fractionalWeight
  rw [integral_mul_const, (gaussianDifference_integral hy).2, Real.sqrt_div (le_of_lt hy)]
  have hp := Real.pi_pos
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem SignedModes.fractional_trace {n k : ℕ} {h : ℕ → ℝ → ℝ}
    (hs : SignedModes n h) (hk : k < n) {z : ℝ} (hz : 0 < z) :
    IntegrableOn (fractionalDifference n k z) (Ioi 0) ∧
    (∫ y in Ioi (0 : ℝ), fractionalWeight z y * h k y) / coeff n k =
      (2/π) * ∫ t in Ioi (0 : ℝ), fractionalDifference n k z t := by
  obtain ⟨hint, he⟩ := fractional_identity (hs.cont _ hk) (hs.integrable _ hk)
    (hs.moment _ hk) hz
  have heq : fractionalDifference n k z = fun t =>
      ((halfLaplace (h k) z - halfLaplace (h k) (z+t^2))/t^2) / coeff n k := by
    funext t
    rw [hs.transform hk hz, hs.transform hk (by positivity), fractionalDifference]
    ring
  rw [heq, he, mul_div_assoc, integral_div]
  exact ⟨hint.div_const _, rfl⟩

/-- The signed jet lower bound in (18), without normalization of the two norms. -/
theorem SignedModes.fractional_test {n i : ℕ} {h : ℕ → ℝ → ℝ}
    (hs : SignedModes n h) (hi : i+2 < n) {z : ℝ} (hz : 0 < z) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    let Δ := z*(S-R)/(1+z*S)
    √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) ≤
      (∫ y in Ioi (0 : ℝ), fractionalWeight z y * h (i+1) y) / coeff n (i+1) := by
  obtain ⟨hi', he⟩ := hs.fractional_trace (show i+1 < n by omega) hz
  rw [he]
  exact fractional_lower hi hz hi'

#print axioms fractional_identity
#print axioms SignedModes.fractional_test

end KiwiLean.R411
