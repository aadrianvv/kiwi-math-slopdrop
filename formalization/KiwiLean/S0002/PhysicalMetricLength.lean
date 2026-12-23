import KiwiLean.S0002.RectifiableArclength
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.Rademacher

/-! Any metric realization of a continuous homogeneous gauge has path
variation at least the integral of the gauge speed. No regularity of an
ambient metric variation clock is assumed, not even absolute continuity;
a possible singular part only increases the length. -/
namespace KiwiLean.S0002.Arclength
noncomputable section
open Real MeasureTheory Set Filter
open scoped ENNReal Interval Topology
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MetricSpace Y]
variable {a b : ℝ} {v : ℝ→E} {V : ℝ→ℝ} {N : E→ℝ}

omit [FiniteDimensional ℝ E] in
private theorem speed_le_deriv_clock {x : ℝ} (ab : x∈Ioo a b)
    (nc : Continuous N) (hom : ∀r : ℝ,0<r →∀u : E,N (r • u)=r*N u)
    (bound : ∀s∈Icc a b,∀t∈Icc a b,s≤t → N (v t-v s)≤V t-V s)
    (dv : DifferentiableAt ℝ v x) (dV : DifferentiableAt ℝ V x) :
    N (deriv v x)≤deriv V x := by
  have hv := nc.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope_left_right.mp dv.hasDerivAt).2
  have hV := (hasDerivAt_iff_tendsto_slope_left_right.mp dV.hasDerivAt).2
  apply le_of_tendsto_of_tendsto hv hV
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ab.2)] with t ht ht'
  change N ((t-x)⁻¹ • (v t-v x)) ≤ (t-x)⁻¹*(V t-V x)
  rw [hom _ (inv_pos.mpr (sub_pos.mpr ht))]
  exact mul_le_mul_of_nonneg_left (bound x ⟨ab.1.le,ab.2.le⟩ t ⟨ab.1.le.trans ht.le,ht'.le⟩ ht.le)
    (inv_pos.mpr (sub_pos.mpr ht)).le

/-- Exact sharp comparison for physical length: no comparison constant,
geodesic, or assumption that the parametrization minimizes length. -/
theorem physical_variation_ge_integral {P : E→Y} (hab : a≤b) (nc : Continuous N)
    (nn : ∀x,0≤N x) (hom : ∀r : ℝ,0<r →∀u : E,N (r • u)=r*N u)
    (metric : ∀x y : E,dist (P x) (P y)=N (x-y))
    (dv : ∀ᵐ x ∂volume.restrict (Ioc a b),DifferentiableAt ℝ v x)
    (rect : BoundedVariationOn (P∘v) (Icc a b)) :
    (∫ t in a..b,N (deriv v t))≤(eVariationOn (P∘v) (Icc a b)).toReal := by
  let V := clock (P∘v) a b
  have aM : a∈Icc a b := left_mem_Icc.mpr hab
  have bM : b∈Icc a b := right_mem_Icc.mpr hab
  have inc : MonotoneOn V (Icc a b) := variationOnFromTo.monotoneOn rect.locallyBoundedVariationOn aM
  have inc' : MonotoneOn V (uIcc a b) := by rwa [uIcc_of_le hab]
  have bd (s) (hs : s∈Icc a b) (t) (ht : t∈Icc a b) (hst : s≤t) : N (v t-v s)≤V t-V s := by
    have H := dist_le_clock hab rect ht hs
    change dist (P (v t)) (P (v s)) ≤ dist (V t) (V s) at H
    simpa only [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (inc hs ht hst)),metric] using H
  have ae : (fun t ↦ N (deriv v t)) ≤ᵐ[volume.restrict (Ioc a b)] deriv V := by
    rw [← restrict_Ioo_eq_restrict_Ioc] at dv ⊢
    rw [ae_restrict_iff' measurableSet_Ioo] at dv
    rw [Filter.EventuallyLE,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [dv,inc.ae_differentiableWithinAt_of_mem] with x dx dg hx
    exact speed_le_deriv_clock hx nc hom bd (dx hx)
      ((dg ⟨hx.1.le,hx.2.le⟩).differentiableAt (Icc_mem_nhds hx.1 hx.2))
  have C := inc'.intervalIntegrable_deriv
  have absbd : ∀ᵐ t ∂volume.restrict (Ioc a b), ‖N (deriv v t)‖ ≤ deriv V t := by
    filter_upwards [ae] with t ht
    change N (deriv v t) ≤ deriv V t at ht
    rw [Real.norm_eq_abs,abs_of_nonneg (nn _)]
    exact ht
  have L : IntegrableOn (fun t ↦ N (deriv v t)) (Ioc a b) :=
    C.1.mono' (nc.comp_stronglyMeasurable (stronglyMeasurable_deriv v)).aestronglyMeasurable absbd
  have D := integral_mono_ae L C.1 ae
  rw [intervalIntegral.integral_of_le hab]
  apply D.trans
  rw [←intervalIntegral.integral_of_le hab]
  have endv := inc'.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (inc aM bM hab))] at endv
  simpa only [V,clock,variationOnFromTo.self,sub_zero,variationOnFromTo.eq_of_le _ _ hab,inter_self] using endv.2

#print axioms physical_variation_ge_integral
end
end KiwiLean.S0002.Arclength
