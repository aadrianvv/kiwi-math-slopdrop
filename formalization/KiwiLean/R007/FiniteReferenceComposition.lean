import KiwiLean.R007.FinitePinTransfer
/-! Algebraic removal of a positive stationary endpoint prefactor at the actual shared rate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem finite_reference_of_stationary_boxes {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    (∃ θ : ℝ, 0≤θ ∧ ∀ l r : ℝ, l<r → ∃ z : ℝ,0<z ∧
       Tendsto (fun t => exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t l r)/independentPinMass l r) atTop (𝓝 z)) →
    ∃ θ C : ℝ, 0 ≤ θ ∧ 0 < C ∧ Tendsto (fun t => exp (θ*t) *
      P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}) atTop (𝓝 C) := by
  rintro ⟨θ,hθ,R⟩
  obtain ⟨C,hC,lim⟩ := finite_reference_prefactor_at law R
  exact ⟨θ,C,hθ,hC,lim⟩
#print axioms finite_reference_of_stationary_boxes
end KiwiLean.R007.Gaussian
