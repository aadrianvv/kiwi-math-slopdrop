import KiwiLean.R007.CommonCausalClaims
import KiwiLean.R007.ChosenMarkPrefactors
import KiwiLean.R007.ChosenPerronRectangles
/-! The same genuine killed-OU eigensystem gives the state rectangles and arbitrary endpoint marks. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal KiwiLean.P4a.Moving
open scoped ENNReal Topology

theorem common_causal_rate {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {I:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀u,HasLaw ⇑(I u) (gaussianReal 0 (‖u‖₊^2)) P):
    ∃(θ:ℝ)(l r:Set Ω→ℝ),0≤θ ∧ HasCausalBoxes P (state I hidden) θ ∧ HasCausalMarks P (state I hidden) θ l r:=by
  obtain ⟨T,K,θ,δ,A,p,q,h,hk,hl⟩:=causal_killed_asymptotic law
  obtain ⟨l,r,M⟩:=chosen_mark_prefactors law h hk hl
  exact ⟨θ,l,r,h.rate,chosen_perron_rectangles h hk hl,M⟩
end KiwiLean.R007.Gaussian
