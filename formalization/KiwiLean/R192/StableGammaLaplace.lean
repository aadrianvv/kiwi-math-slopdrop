import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R192 §1: scalar Laplace exponent of the stable jump intensity

The cancellation at zero is substantive: the Lévy density alone is
not integrable there. We prove integrability by two explicit bounds,
then integrate by parts using the vanishing boundary products and
the Gamma integral. The theorem is deterministic, not a Poisson
construction or a random-matrix assertion.
-/

set_option autoImplicit false

open Real Filter Set MeasureTheory
open scoped Topology

namespace KiwiLean.R192.StableGammaLaplace

/-- The unnormalized Lévy contribution to the Laplace exponent. -/
noncomputable def kernel (α b t : ℝ) : ℝ :=
  (1 - Real.exp (-(b * t))) * t ^ (-1 - α)

private theorem one_sub_exp_nonneg (b t : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    0 ≤ 1 - Real.exp (-(b * t)) :=
  sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb ht)))

private theorem one_sub_exp_le_linear (b t : ℝ) :
    1 - Real.exp (-(b * t)) ≤ b * t := by
  linarith [Real.add_one_le_exp (-(b * t))]

private theorem one_sub_exp_le_one (b t : ℝ) :
    1 - Real.exp (-(b * t)) ≤ 1 :=
  sub_le_self _ (Real.exp_pos _).le

theorem kernel_nonneg (α b : ℝ) (hb : 0 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kernel α b t :=
  mul_nonneg (one_sub_exp_nonneg b t hb ht) (Real.rpow_nonneg ht _)

private theorem linear_times_rpow (b t q : ℝ) (ht : 0 < t) :
    (b * t) * t ^ q = b * t ^ (1 + q) := by
  rw [mul_assoc, Real.rpow_add ht, Real.rpow_one]

theorem kernel_le_near_zero (α b : ℝ) {t : ℝ} (ht : 0 < t) :
    kernel α b t ≤ b * t ^ (-α) := by
  unfold kernel
  calc
    _ ≤ (b * t) * t ^ (-1 - α) :=
      mul_le_mul_of_nonneg_right (one_sub_exp_le_linear b t) (Real.rpow_nonneg ht.le _)
    _ = b * t ^ (-α) := by
      rw [linear_times_rpow _ _ _ ht, show 1 + (-1 - α) = -α by ring]

theorem kernel_le_at_infinity (α b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kernel α b t ≤ t ^ (-1 - α) := by
  unfold kernel
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (one_sub_exp_le_one b t) (Real.rpow_nonneg ht (-1 - α))

private theorem continuousOn_kernel (α b : ℝ) : ContinuousOn (kernel α b) (Ioi 0) := by
  unfold kernel
  refine (show Continuous (fun t : ℝ => 1 - Real.exp (-(b * t))) from by fun_prop).continuousOn.mul
    (continuousOn_id.rpow_const (fun _ ht => Or.inl (ne_of_gt ht)))

/-- At zero use the first-order cancellation of one minus the exponential;
at infinity the original Lévy density is an integrable majorant. -/
theorem integrableOn_kernel {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    IntegrableOn (kernel α b) (Ioi 0) := by
  have p₀ : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -α))
  have pTail : IntegrableOn (fun t : ℝ => t ^ (-1 - α)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have k₀ : IntegrableOn (kernel α b) (Ioc 0 1) := by
    refine (p₀.const_mul b).mono' ?_ ?_
    · exact ((continuousOn_kernel α b).mono (fun _ hx => hx.1)).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg α b hb ht.1.le)]
      exact kernel_le_near_zero α b ht.1
  have kTail : IntegrableOn (kernel α b) (Ioi 1) := by
    refine pTail.mono' ?_ ?_
    · exact ((continuousOn_kernel α b).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [self_mem_ae_restrict (μ := volume) (measurableSet_Ioi (a := (1 : ℝ)))]
        with t ht
      have hPos : 0 ≤ t := zero_le_one.trans (le_of_lt ht)
      rw [Real.norm_eq_abs, abs_of_nonneg (kernel_nonneg α b hb hPos)]
      exact kernel_le_at_infinity α b hPos
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1)]
  exact k₀.union kTail

private theorem boundary_at_zero {α b : ℝ} (hα₁ : α < 1) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-(b * t))) * t ^ (-α)) (𝓝[>] 0) (𝓝 0) := by
  have positive : 0 < 1 - α := sub_pos.mpr hα₁
  have boundTends : Tendsto (fun t : ℝ => b * t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have continuous := (Real.continuousAt_rpow_const 0 (1 - α) (Or.inr positive.le))
    have small : Tendsto (fun t : ℝ => t ^ (1 - α)) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ (1 - α))) :=
      continuous.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow positive.ne', mul_zero] using small.const_mul b
  have eventuallyPositive : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  refine squeeze_zero' (eventuallyPositive.mono ?_) (eventuallyPositive.mono ?_) boundTends
  · exact fun t ht => mul_nonneg (one_sub_exp_nonneg b t hb ht.le) (Real.rpow_nonneg ht.le _)
  · exact fun t ht =>
      (mul_le_mul_of_nonneg_right (one_sub_exp_le_linear b t) (Real.rpow_nonneg ht.le (-α))).trans_eq
        (by rw [linear_times_rpow _ _ _ ht, sub_eq_add_neg])

private theorem boundary_at_infinity {α b : ℝ} (hα : 0 < α) (hb : 0 ≤ b) :
    Tendsto (fun t : ℝ => (1 - Real.exp (-(b * t))) * t ^ (-α)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_rpow_neg_atTop hα)
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      mul_nonneg (one_sub_exp_nonneg b t hb ht) (Real.rpow_nonneg ht _)
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun t ht =>
      (mul_le_mul_of_nonneg_right (one_sub_exp_le_one b t) (Real.rpow_nonneg ht _)).trans_eq (one_mul _)

/-- The exact normalized scalar Laplace identity, including test
parameter zero. Gamma is the actual Mathlib real Gamma function. -/
theorem normalized_laplace {α b : ℝ} (hα : 0 < α) (hα₁ : α < 1) (hb : 0 ≤ b) :
    (α / Real.Gamma (1 - α)) * (∫ t : ℝ in Ioi 0, kernel α b t) = b ^ α := by
  rcases hb.eq_or_lt with zero | positive
  · subst b
    simp [kernel, Real.zero_rpow hα.ne']
  let u (t : ℝ) := 1 - Real.exp (-(b * t))
  let u' (t : ℝ) := b * Real.exp (-(b * t))
  let v (t : ℝ) := t ^ (-α)
  let v' (t : ℝ) := (-α) * t ^ (-α - 1)
  have du (t : ℝ) (_ : t ∈ Ioi 0) : HasDerivAt u (u' t) t := by
    have h := (Real.hasDerivAt_exp (-(b*t))).comp t (((hasDerivAt_id t).const_mul b).neg)
    simpa [u, u', id_eq, mul_comm, Function.comp_def, Pi.neg_apply] using h.const_sub (1 : ℝ)
  have dv (t : ℝ) (ht : t ∈ Ioi 0) : HasDerivAt v (v' t) t := by
    simpa only [v, v'] using Real.hasDerivAt_rpow_const (x := t) (p := -α) (Or.inl ht.ne')
  have leftIdentity : (fun t => u t * v' t) = fun t => (-α) * kernel α b t := by
    funext t
    unfold u v' kernel
    rw [show -α - 1 = -1 - α by ring]
    ring
  have rightIdentity : (fun t => u' t * v t) =
      fun t => b * (t ^ (-α) * Real.exp (-(b * t))) := by
    funext t
    unfold u' v
    ring
  have iLeft : IntegrableOn (u * v') (Ioi 0) := by
    rw [Pi.mul_def, leftIdentity]
    exact (integrableOn_kernel hα hα₁ hb).const_mul (-α)
  have iRight : IntegrableOn (u' * v) (Ioi 0) := by
    rw [Pi.mul_def, rightIdentity]
    refine Integrable.const_mul ?_ b
    simpa only [IntegrableOn, Real.rpow_one, neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (by linarith : -1 < -α) zero_lt_one positive)
  have parts := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) du dv iLeft iRight
    (boundary_at_zero hα₁ hb) (boundary_at_infinity hα hb)
  have gammaValue : (∫ t : ℝ in Ioi 0, t ^ (-α) * Real.exp (-(b * t))) =
      (1 / b) ^ (1 - α) * Real.Gamma (1 - α) := by
    simpa only [show 1 - α - 1 = -α by ring] using
      (Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 - α) (by linarith) positive)
  have scale : b * (1 / b) ^ (1 - α) = b ^ α := by
    rw [Real.div_rpow zero_le_one positive.le, Real.one_rpow, mul_one_div]
    calc
      _ = b ^ (1 - (1 - α)) := by
        simpa only [Real.rpow_one] using (Real.rpow_sub positive 1 (1 - α)).symm
      _ = b ^ α := by congr 1; ring
  rw [leftIdentity, rightIdentity, integral_const_mul, integral_const_mul,
    gammaValue, ← mul_assoc, scale, sub_self, zero_sub] at parts
  have raw : α * (∫ t : ℝ in Ioi 0, kernel α b t) = b ^ α * Real.Gamma (1 - α) := by
    linarith [parts]
  have gammaPos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα₁)
  rw [div_mul_eq_mul_div, raw, mul_div_cancel_right₀ _ gammaPos.ne']

end KiwiLean.R192.StableGammaLaplace
