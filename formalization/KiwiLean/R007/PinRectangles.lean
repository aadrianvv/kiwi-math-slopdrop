import KiwiLean.R007.PinRectangleComparison
import KiwiLean.R007.CausalRectangle
/-! The two-sided white-noise box has a positive leading coefficient at the genuine causal Perron rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped NNReal ENNReal Topology

theorem white_rectangle_prefactor {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P') :
    ∃ θ : ℝ, 0 ≤ θ ∧ ∀ l r : ℝ, l < r → ∃ c : ℝ, 0 < c ∧
      Tendsto (fun t => exp (θ*t) * P.real (freeGrid J t ∩ whiteBox J t l r) / independentPinMass l r) atTop (𝓝 c) := by
  obtain ⟨θ,hθ,R⟩ := stationary_rectangle_prefactor law'
  exact ⟨θ,hθ,white_rectangle_prefactor_at law law' R⟩
#print axioms white_box_mass
#print axioms white_rectangle_prefactor
end KiwiLean.R007.Gaussian
