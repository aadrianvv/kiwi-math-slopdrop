import KiwiLean.R007.ReferenceRatio
import KiwiLean.R007.StationarySurvivalVanishes
/-! The shared exponent in the stationary/finite pin-transfer theorem is
strictly positive. A sparse deterministic grid makes the aggregate of its
N observations have L² norm at most √(2N). Gaussian marginal
anti-concentration then rules out a nonvanishing survival mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal RealInnerProductSpace Topology

theorem matched_positive_prefactors {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q) :
    let F := fun t => P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}
    let G := fun t => Q.real (window (state I hidden) readout (grid t) 0)
    ∃ θ C D : ℝ, 0 < θ ∧ 0 < C ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t)*F t) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t => F t/G t) atTop (𝓝 (C/D)) := by
  obtain ⟨θ,C,D,hθ,hC,hD,f,g,z⟩ := finite_to_stationary_ratio law law'
  refine ⟨θ,C,D,lt_of_le_of_ne hθ ?_,hC,hD,f,g,z⟩
  rintro rfl
  simp only [zero_mul,exp_zero,one_mul] at g
  exact hD.ne' (tendsto_nhds_unique g (stationary_survival_vanishes law'))

#print axioms matched_positive_prefactors
#print axioms stationary_survival_vanishes
end KiwiLean.R007.Gaussian
