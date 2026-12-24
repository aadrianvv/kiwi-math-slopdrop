import KiwiLean.R007.CutDisagreement
import KiwiLean.R007.CausalBlockBand
/-! A nonconstant perturbation may change the unit-window event only in one scalar barrier band. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace symmDiff

theorem causal_block_disagreement {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) (s : ℝ) (b f : ℚ → ℝ)
    {u : ℝ} (hu : 0 ≤ u) (hb : ∀ q, |b q-f q| ≤ u) :
    P.real (causalBlock J s b ∆ causalBlock J s f) ≤ (2*u)/exp (-1/2) := by
  let := (law 0).hasGaussianLaw.isProbabilityMeasure
  refine (measureReal_mono (s₂:=causalBlock J s (fun q => f q+u) \ causalBlock J s (fun q => f q+(-u))) ?_).trans ?_
  · exact cut_disagreement (fun q w => J ((hidden 0).load (s+grid 1 q)) w) b f hu hb
  · simpa only [sub_neg_eq_add,← two_mul] using causal_block_band law s f (l := -u) (r := u) (neg_le_self hu)

#print axioms causal_block_disagreement
end KiwiLean.R007.Gaussian
