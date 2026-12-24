import KiwiLean.S0005.FoldDecoder
import KiwiLean.S0005.ScalarAngle
import KiwiLean.S0005.EvenRecovery
import KiwiLean.S0005.Ranked

/-! # Recovery in the plane from just one angular coordinate -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Fold
set_option autoImplicit false

theorem Fold.coefficient_scalar {w : ℝ → ℂ} (mw : Measurable w) (k : ℤ) :
    coefficient k (scalar w) = fourier k (angular w) + fourier (-k) (angular w) := by
  have eq : scalar w = (angular w).map projection := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [scalar,angular,ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map projection_cont.measurable (phase_measurable.comp mw)]
  rw [eq,coefficient,ProbabilityMeasure.toMeasure_map,
    integral_map projection_cont.measurable.aemeasurable (test k).continuous.aestronglyMeasurable]
  have bound (j : ℤ) : Integrable (fun u : Circle => (u:ℂ)^j) (angular w : Measure Circle) :=
    (BoundedContinuousFunction.mkOfCompact (⟨fun u => (u:ℂ)^j,
      continuous_subtype_val.zpow₀ j (fun u => Or.inl (Circle.coe_ne_zero u))⟩ : C(Circle,ℂ))).integrable _
  simp only [test_projection,fourier,integral_add (bound k) (bound (-k))]

theorem Brownian.recover_axis {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : ℝ → Ω → ℂ} (h : Brownian μ W) :
    ∃ D : ScalarLaw → AxisLaw, @Measurable _ _ (borel ScalarLaw) (borel AxisLaw) D ∧
      ∀ᵐ ω ∂μ, D (scalar (fun t => W t ω)) = unitTime.map (fun t => axes (W t ω)) := by
  let : MeasurableSpace ScalarLaw := borel ScalarLaw
  have : BorelSpace ScalarLaw := ⟨rfl⟩
  apply Fold.decode (μ := μ) (g := fun ω => scalar (fun t => W t ω)) (W := W)
    h.path_measurable h.continuous
  apply (h.dynkin_of_compensated h.compensated).recover_even
  intro k
  refine ⟨coefficient k,(coefficient_cont k).measurable,?_⟩
  filter_upwards [h.angular_coeff k,h.angular_coeff (-k)] with ω a b
  rw [coefficient_scalar (h.path_measurable ω),a,b]
  rfl

#print axioms Brownian.recover_axis
end KiwiLean.S0005
