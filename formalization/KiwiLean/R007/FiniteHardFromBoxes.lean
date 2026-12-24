import KiwiLean.R007.CommonCausalClaims
import KiwiLean.R007.PinRectangleComparison
import KiwiLean.R007.FinitePinTransfer
/-! Transfer one chosen causal rate to the hard finite white reference. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal KiwiLean.P4a.Moving
open scoped ENNReal Topology

theorem hard_from_causal_boxes {Ω Ω':Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P:Measure Ω}
    [IsProbabilityMeasure P] {Q:Measure Ω'} [IsProbabilityMeasure Q]
    {J:Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} {I:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 Q)}
    (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (law':∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) Q)
    {θ:ℝ} (B:HasCausalBoxes Q (state I hidden) θ):
    ∃ C:ℝ,0<C ∧ Tendsto (fun t=>exp (θ*t)*P.real {w|∀q:ℚ,J (interior t (grid t q)) w≤0}) atTop (𝓝 C):=
  finite_reference_prefactor_at law (white_rectangle_prefactor_at law law' B)
#print axioms hard_from_causal_boxes
end KiwiLean.R007.Gaussian
