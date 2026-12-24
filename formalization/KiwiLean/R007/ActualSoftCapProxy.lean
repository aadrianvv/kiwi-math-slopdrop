import KiwiLean.R007.CappedBarrierMarks
import KiwiLean.R007.MarkedCausalLimit
/-! The positive-width, fixed-cap proxy genuinely converges. Neither cap is
replaced by one terminal inequality: all its soft path constraints remain. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a
open scoped ENNReal Topology

theorem fixed_soft_cap_proxy {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ : ℝ, 0≤θ ∧ ∀ L : ℝ,0≤L → ∀ D η e : ℝ, ∃ d : ℝ,0≤d ∧
      Tendsto (fun S => exp (θ*S)*P.real (twoSoftCaps (state J hidden) L D η e S)) atTop (𝓝 d) := by
  obtain ⟨θ,l,r,hθ,H⟩ := stationary_mark_prefactors law
  refine ⟨θ,hθ,?_⟩
  intro L hL D η e
  have E := H (left_soft_cap_meas L hL D η e) (rightWindowTime L) (right_window_nonneg hL)
      (right_soft_cap_meas L D η e)
  simp_rw [two_soft_caps_eq] at E
  exact ⟨_,ge_of_tendsto E (Eventually.of_forall fun _=>mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg),E⟩
#print axioms fixed_soft_cap_proxy
end KiwiLean.R007.Gaussian
