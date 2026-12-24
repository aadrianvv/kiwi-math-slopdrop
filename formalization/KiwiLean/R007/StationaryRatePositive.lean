import KiwiLean.R007.StationarySurvivalVanishes
/-! Any actual stationary positive leading coefficient forces a strictly
positive exponent. In particular this applies to the actual matched
stationary and hard finite cutoff equivalent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal Topology
theorem stationary_rate_pos {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω}
    [IsProbabilityMeasure P] {J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {θ D:ℝ} (hθ:0≤θ) (hD:0<D)
    (rate:Tendsto (fun t=>exp (θ*t)*P.real (window (state J hidden) (fun z=>z (0:Fin 2)) (grid t) 0)) atTop (𝓝 D)) : 0<θ := by
  apply lt_of_le_of_ne hθ
  rintro rfl
  simp only [zero_mul,exp_zero,one_mul] at rate
  exact hD.ne' (tendsto_nhds_unique rate (stationary_survival_vanishes law))
#print axioms stationary_rate_pos
end KiwiLean.R007.Gaussian
