import KiwiLean.R007.SparseSurvivalCriterion
import KiwiLean.R007.SparseObservationLaw
/-! True Ornstein--Uhlenbeck finite-horizon survival vanishes; takes no
assumption about the value of its Perron exponent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal Topology

theorem stationary_survival_vanishes {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    [IsProbabilityMeasure P] {J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    Tendsto (fun t=>P.real (window (state J hidden) (fun z=>z (0:Fin 2)) (grid t) 0)) atTop (𝓝 0) :=
  sparse_survival_criterion _ (fun _t=>window_meas (state_meas J hidden)
    (measurable_pi_apply (0:Fin 2)) _ _) (sparseSample J) (sparse_sample_law J law)
    (fun n nn=>sparse_normsum J n nn) (force_sparse_sample J)
#print axioms stationary_survival_vanishes
end KiwiLean.R007.Gaussian
