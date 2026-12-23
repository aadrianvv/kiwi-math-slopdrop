import KiwiLean.R404.Dec23GPSBumpExpectation
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The original GPS estimate concerns the mass of a fixed inner ball,
not a bound on total mass on the whole plane. This is the direct local
form, with no second moment imposed on the complement of the window. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology BoundedContinuousFunction
namespace KiwiLean.R404.GPSBump

variable {Z ι : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
theorem window_bound (μ : FiniteMeasure Z) {U : Set Z} (meas : MeasurableSet U)
    (b : Z →ᵇ ℝ) (unit : ∀ z, b z≤1) (supp : ∀ z ∉ U, b z=0) :
    evaluate b μ ≤ (μ:Measure Z).real U := by
  have E : ∀ z, b z ≤ U.indicator (fun _ => (1:ℝ)) z := by
    intro z; by_cases h : z ∈ U <;> simp [h,supp,unit]
  have H := integral_mono (b.integrable (μ:=(μ:Measure Z))) ((integrable_const (1:ℝ)).indicator meas) E
  simpa only [evaluate,integral_indicator_const (1:ℝ) meas,smul_eq_mul,mul_one] using H

variable [MeasurableSpace (FiniteMeasure Z)] [OpensMeasurableSpace (FiniteMeasure Z)]

theorem second_of_window (ν : ProbabilityMeasure (FiniteMeasure Z)) {U : Set Z} (meas : MeasurableSet U)
    (b : Z →ᵇ ℝ) (nn : ∀ z, 0≤b z) (unit : ∀ z, b z≤1) (supp : ∀ z ∉ U, b z=0)
    {C : ℝ} (M : Second (ν:Measure (FiniteMeasure Z)) (fun μ => (μ:Measure Z).real U) C) :
    Second (ν:Measure (FiniteMeasure Z)) (evaluate b) C := by
  have bound (μ : FiniteMeasure Z) : evaluate b μ ^ 2 ≤ ((μ:Measure Z).real U)^2 :=
    pow_le_pow_left₀ (integral_nonneg nn) (window_bound μ meas b unit supp) _
  have B : Integrable (fun μ => evaluate b μ ^2) (ν:Measure (FiniteMeasure Z)) :=
    M.1.mono' (((FiniteMeasure.continuous_integral_boundedContinuousFunction b).pow 2).measurable.aestronglyMeasurable)
      (Eventually.of_forall (fun μ => (abs_of_nonneg (sq_nonneg _)).trans_le (bound μ)))
  exact ⟨B,(integral_mono B M.1 bound).trans M.2⟩

theorem expected_bump_of_local_second {l : Filter ι} [NeBot l] {p : ι → ProbabilityMeasure (FiniteMeasure Z)}
    {v : ProbabilityMeasure (FiniteMeasure Z)} (weak : Tendsto p l (𝓝 v)) {U : Set Z} (meas : MeasurableSet U)
    (b : Z →ᵇ ℝ) (nn : ∀ z, 0≤b z) (unit : ∀ z, b z≤1) (supp : ∀ z ∉ U, b z=0)
    {C : ℝ} (hc : 0≤C)
    (moment : ∀ᶠ i in l, Second (p i : Measure (FiniteMeasure Z)) (fun μ => (μ:Measure Z).real U) C) :
    Tendsto (fun i => ∫ m, evaluate b m ∂(p i:Measure (FiniteMeasure Z))) l
      (𝓝 (∫ m, evaluate b m ∂(v:Measure (FiniteMeasure Z)))) :=
  expected_bump weak b nn hc (moment.mono (fun _ => second_of_window _ meas b nn unit supp))

#print axioms expected_bump_of_local_second
end KiwiLean.R404.GPSBump
