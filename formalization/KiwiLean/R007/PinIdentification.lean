import KiwiLean.R007.PinFamilyGram
import KiwiLean.R007.JointGramLaw
/-! Equality of the complete joint law of the countable observations and both endpoint pins, across different driving and probability spaces. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
theorem white_causal_joint_law {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω}
    {P' : Measure Ω'}
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    {J' : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P')}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (law' : ∀ u, HasLaw ⇑(J' u) (gaussianReal 0 (‖u‖₊^2)) P')
    {T : ℝ} (hT : 0 ≤ T) :
    IdentDistrib (fun w i => J (whiteFamily T i) w) (fun w i => J' (causalFamily T i) w) P P' :=
  joint_gram_law law law' (whiteFamily T) (causalFamily T) (white_causal_gram hT)
#print axioms white_causal_joint_law
end KiwiLean.R007.Gaussian
