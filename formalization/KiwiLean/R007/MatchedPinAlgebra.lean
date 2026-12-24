import KiwiLean.R007.FinitePinTransfer
/-! Common box rates give an actual positive ratio, not just equal logarithmic exponents. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem finite_ratio_of_pin_limits {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) {G : ℝ → ℝ}
    (H : ∃ θ D : ℝ, 0≤θ ∧ 0<D ∧ Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
       ∀ l r : ℝ, l<r → ∃ z : ℝ, 0<z ∧ Tendsto (fun t => exp (θ*t)*P.real (freeGrid J t ∩ whiteBox J t l r)/independentPinMass l r) atTop (𝓝 z)) :
    let F := fun t => P.real {w | ∀ q : ℚ, J (interior t (grid t q)) w ≤ 0}
    ∃ θ C D : ℝ, 0 ≤ θ ∧ 0 < C ∧ 0 < D ∧
      Tendsto (fun t => exp (θ*t)*F t) atTop (𝓝 C) ∧
      Tendsto (fun t => exp (θ*t)*G t) atTop (𝓝 D) ∧
      Tendsto (fun t => F t/G t) atTop (𝓝 (C/D)) := by
  obtain ⟨θ,D,hθ,hD,g,R⟩ := H
  obtain ⟨C,hC,f⟩ := finite_reference_prefactor_at law R
  refine ⟨θ,C,D,hθ,hC,hD,f,g,(f.div g hD.ne').congr' (Eventually.of_forall fun t => ?_)⟩
  apply mul_div_mul_left _ _ (exp_ne_zero _)
#print axioms finite_ratio_of_pin_limits
end KiwiLean.R007.Gaussian
