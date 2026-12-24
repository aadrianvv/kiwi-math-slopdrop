import KiwiLean.R007.CommonCausalRate
import KiwiLean.R007.FiniteHardFromBoxes
import KiwiLean.R007.WhiteSoftCapLaw
/-! Simultaneous capture of the finite hard positive prefactor and all the
true white pinned soft-cap limits. The exponent is not chosen twice. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology

theorem common_soft_cap_rate {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ,0≤θ ∧ 0<C ∧
      Tendsto (fun t=>exp (θ*t)*P.real {w|∀q : ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C) ∧
      ∀L:ℝ,0≤L → ∀D η e:ℝ, ∃ d:ℝ,0≤d ∧
        Tendsto (fun S=>exp (θ*S)*P.real (whiteCapProxy J L D η e S)) atTop (𝓝 d) := by
  obtain ⟨Ω',m,Q,hQ,I,L'⟩ := exists_family KiwiLean.P4a.Driving
  obtain ⟨θ,al,ar,ht,boxes,H⟩:=common_causal_rate L'
  obtain ⟨C,cpos,chard⟩:=hard_from_causal_boxes law L' boxes
  refine ⟨θ,C,ht,cpos,chard,?_⟩
  intro L hL D η e
  have E := H (left_soft_cap_meas L hL D η e) (rightWindowTime L) (right_window_nonneg hL)
    (right_soft_cap_meas L D η e)
  simp_rw [two_soft_caps_eq] at E
  refine ⟨_,ge_of_tendsto E (Eventually.of_forall fun _=>mul_nonneg (exp_pos _).le ENNReal.toReal_nonneg),E.congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0:ℝ)] with S hS
  rw [white_cap_is_causal law L' hL hS]
end KiwiLean.R007.Gaussian
