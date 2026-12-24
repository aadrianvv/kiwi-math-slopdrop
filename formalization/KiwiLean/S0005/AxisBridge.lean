import KiwiLean.S0005.AxisHeat
import KiwiLean.S0005.AxisIntegrable
import KiwiLean.S0005.AxisReadout

/-! # The general scalar decoder applied to Euclidean Brownian paths -/
noncomputable section
namespace KiwiLean.S0005.Axis.Polar
open MeasureTheory Fold Set
set_option autoImplicit false

variable {d : ℕ} {e : Space d}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → Space d}

def axial (e : Space d) (he : ‖e‖ = 1) (W : ℝ → Ω → Space d) (t : ℝ) (ω : Ω) : Segment :=
  ⟨direction e W t ω,abs_le.mp ((proj_bound _ _).trans_eq he)⟩

theorem Brownian.path_meas (h : Brownian μ W) (ω : Ω) : Measurable (fun t => W t ω) :=
  h.measurable.comp (measurable_id.prodMk measurable_const)

theorem Brownian.axis_meas (h : Brownian μ W) (he : ‖e‖ = 1) (ω : Ω) :
    Measurable (fun t => axial e he W t ω) :=
  ((proj_meas e).comp (h.path_meas ω)).subtype_mk

variable [IsProbabilityMeasure μ]

theorem Brownian.avoid_poles (h : Brownian μ W) (hd : 2 ≤ d) (he : ‖e‖ = 1) :
    ∀ᵐ ω ∂μ, ∀ᵐ t ∂time, weight (axial e he W t ω) ≠ 0 := by
  have m : MeasurableSet {u : ℝ × Ω | weight (direction e W u.1 u.2) ≠ 0} := by
    have q : Measurable (fun u : ℝ × Ω => weight (direction e W u.1 u.2)) :=
      (show Continuous weight by unfold weight; fun_prop).measurable.comp
        ((proj_meas e).comp h.measurable)
    exact q (measurableSet_singleton (0:ℝ)).compl
  apply (Measure.ae_ae_comm (μ := time) (ν := μ)
    (p := fun t ω => weight (direction e W t ω) ≠ 0) m).mp
  unfold time
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  filter_upwards [h.interior (heat hd he) ht.1 ht.2] with ω a
  obtain ⟨l,u⟩ := abs_lt.mp a
  exact (show 0 < weight (direction e W t ω) by unfold weight; nlinarith).ne'

theorem Brownian.scalar_of_moments (h : Brownian μ W) (hd : 2 ≤ d) (he : ‖e‖ = 1)
    (a : Moments μ (Data.path (radius W) (direction e W)) d) :
    ∃ D : ScalarLaw → AxisLaw, @Measurable _ _ (borel ScalarLaw) (borel AxisLaw) D ∧
      ∀ᵐ ω ∂μ, D (observe (axial e he W) ω) =
        unitTime.map (fun t => (‖W t ω‖^2,proj e (W t ω))) := by
  refine readout (r := radius W) (h.axis_meas he) ?_ ?_ (h.avoid_poles hd he) a
  · exact fun ω => (h.path_meas ω).norm.pow_const _
  exact h.continuous.mono fun _ c => c.norm.pow _

#print axioms Brownian.scalar_of_moments
end KiwiLean.S0005.Axis.Polar
