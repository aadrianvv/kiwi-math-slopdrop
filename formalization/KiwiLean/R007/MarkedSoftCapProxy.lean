import KiwiLean.R007.SoftMarkedPairCore
import KiwiLean.R007.MarkedCausalLimit
/-! Genuine rank-one factorization for the two fixed soft cap windows with
arbitrary extra endpoint observations. These need not be monotone or
non-null; subtracting probabilities for small pin widths is a separate step. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal KiwiLean.P4a.Moving
open scoped ENNReal Topology

theorem stationary_marked_soft_proxies {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J:KiwiLean.P4a.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P):
    let Z:=state J hidden
    ∃ (θ:ℝ) (left right:Set Ω→ℝ),0≤θ ∧
      SoftMarkedPair P Z θ left right := by
  intro Z
  obtain ⟨θ,left,right,hθ,K⟩:=stationary_mark_prefactors law
  exact ⟨θ,left,right,hθ,soft_marked_pair_of_past_future P Z θ left right K⟩
end KiwiLean.R007.Gaussian
